// Nonogram solver — exact line-automaton DP propagation + most-constrained DFS.
//
// Reads puzzles from MAKEFUN_INPUT_DIR (default /input): one subdirectory per
// puzzle, each holding puzzle.txt. Writes MAKEFUN_OUTPUT_DIR/<id>/solution.txt
// for every puzzle id (ids are the sorted directory names).
//
// Fully deterministic: no wall clock, no randomness, no environment input.
// All search budgets are counted in work units (DFS nodes / line solves).

import * as fs from "node:fs";
import * as path from "node:path";

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const COUNT_CAP = 1e12; // cap for placement counting (avoids float blow-up)

// Shared work budget across the whole puzzle set in one run, charged in the
// same line-solve work units as the per-puzzle line cap. Once it is spent,
// the current and all later puzzles run in starvation mode (root propagation
// only, no DFS branching), so the total runtime of a set stays bounded no
// matter how hard the individual puzzles are.
const GLOBAL = { lineOps: 0, cap: 500000 };

// ---------------------------------------------------------------------------
// Line automaton.
//
// For a line with blocks b[0..B-1], a DP state is (blockIdx, runLen):
//   runLen == 0      -> not currently inside a block (gap / boundary)
//   runLen  > 0      -> inside block blockIdx, runLen cells filled so far
// State id = blockIdx * S + runLen, where S = maxBlock + 1.
// trans[id * 2 + 0] = next state after an EMPTY cell  (-1 if impossible)
// trans[id * 2 + 1] = next state after a FILLED cell (-1 if impossible)
// Accepting states at end of line: (B, 0), and (B-1, blocks[B-1]) if B > 0.
// ---------------------------------------------------------------------------
function buildLine(blocks) {
  const B = blocks.length;
  let maxBlock = 0;
  for (const b of blocks) if (b > maxBlock) maxBlock = b;
  const S = maxBlock + 1;
  const numStates = (B + 1) * S;
  const trans = new Int32Array(numStates * 2).fill(-1);
  const accept = new Uint8Array(numStates);
  for (let b = 0; b <= B; b++) {
    for (let r = 0; r < S; r++) {
      const valid = r === 0 || (b < B && r <= blocks[b]);
      if (!valid) continue;
      const id = b * S + r;
      // EMPTY move
      if (r === 0) trans[id * 2] = b * S;
      else if (b < B && r === blocks[b]) trans[id * 2] = (b + 1) * S;
      // FILLED move
      if (b < B) {
        if (r === 0) trans[id * 2 + 1] = b * S + 1;
        else if (r < blocks[b]) trans[id * 2 + 1] = b * S + r + 1;
      }
    }
  }
  accept[B * S] = 1;
  if (B > 0) accept[(B - 1) * S + blocks[B - 1]] = 1;
  return { blocks, B, S, numStates, trans, accept };
}

// ---------------------------------------------------------------------------
// Exact line analysis (deduction only): forward/backward reachability over
// the automaton, boolean arrays only — no placement counting. This is the
// propagation hot path, so it writes into caller-owned scratch buffers
// (fwd / bwd: (maxN + 1) rows of Uint8Array sized for the puzzle's largest
// automaton) instead of allocating fresh 2D arrays on every call.
// Fills possF[i] / possE[i] with whether cell i can still be FILLED / EMPTY
// in some completion consistent with the blocks and the current cell states.
// Returns false on contradiction (some cell can be neither, or no completion
// exists at all).
// ---------------------------------------------------------------------------
function lineAnalyze(L, st, possF, possE, fwd, bwd) {
  const n = st.length;
  const NS = L.numStates;
  const tr = L.trans;
  for (let i = 0; i <= n; i++) {
    fwd[i].fill(0, 0, NS);
    bwd[i].fill(0, 0, NS);
  }
  fwd[0][0] = 1;
  for (let i = 0; i < n; i++) {
    const fi = fwd[i];
    const fn = fwd[i + 1];
    const c = st[i];
    const aE = c !== FILLED;
    const aF = c !== EMPTY;
    for (let s = 0; s < NS; s++) {
      if (!fi[s]) continue;
      if (aE) {
        const t = tr[s * 2];
        if (t >= 0) fn[t] = 1;
      }
      if (aF) {
        const t = tr[s * 2 + 1];
        if (t >= 0) fn[t] = 1;
      }
    }
  }
  let ok = false;
  for (let s = 0; s < NS; s++) {
    if (fwd[n][s] && L.accept[s]) {
      ok = true;
      break;
    }
  }
  if (!ok) return false;
  for (let s = 0; s < NS; s++) bwd[n][s] = L.accept[s];
  for (let i = n - 1; i >= 0; i--) {
    const bi = bwd[i];
    const bn = bwd[i + 1];
    const c = st[i];
    const aE = c !== FILLED;
    const aF = c !== EMPTY;
    for (let s = 0; s < NS; s++) {
      if (aE) {
        const t = tr[s * 2];
        if (t >= 0 && bn[t]) {
          bi[s] = 1;
          continue;
        }
      }
      if (aF) {
        const t = tr[s * 2 + 1];
        if (t >= 0 && bn[t]) bi[s] = 1;
      }
    }
  }
  for (let i = 0; i < n; i++) {
    let f = 0;
    let e = 0;
    const fi = fwd[i];
    const bi = bwd[i];
    const bn = bwd[i + 1];
    const c = st[i];
    for (let s = 0; s < NS; s++) {
      if (!fi[s] || !bi[s]) continue;
      if (c !== EMPTY) {
        const t = tr[s * 2 + 1];
        if (t >= 0 && bn[t]) f = 1;
      }
      if (c !== FILLED) {
        const t = tr[s * 2];
        if (t >= 0 && bn[t]) e = 1;
      }
      if (f && e) break;
    }
    possF[i] = f;
    possE[i] = e;
    if (!f && !e) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Placement counting for one line: number of completions consistent with the
// current cell states (capped at COUNT_CAP). Also returns the forward and
// backward count tables so the caller can score individual cells by how many
// completions pass through each value.
// ---------------------------------------------------------------------------
function lineCount(L, st) {
  const n = st.length;
  const NS = L.numStates;
  const tr = L.trans;
  const fwd = new Array(n + 1);
  const bwd = new Array(n + 1);
  for (let i = 0; i <= n; i++) {
    fwd[i] = new Float64Array(NS);
    bwd[i] = new Float64Array(NS);
  }
  fwd[0][0] = 1;
  for (let i = 0; i < n; i++) {
    const fi = fwd[i];
    const fn = fwd[i + 1];
    const c = st[i];
    const aE = c !== FILLED;
    const aF = c !== EMPTY;
    for (let s = 0; s < NS; s++) {
      const v = fi[s];
      if (!v) continue;
      if (aE) {
        const t = tr[s * 2];
        if (t >= 0) fn[t] = Math.min(COUNT_CAP, fn[t] + v);
      }
      if (aF) {
        const t = tr[s * 2 + 1];
        if (t >= 0) fn[t] = Math.min(COUNT_CAP, fn[t] + v);
      }
    }
  }
  let total = 0;
  for (let s = 0; s < NS; s++) {
    if (L.accept[s]) total = Math.min(COUNT_CAP, total + fwd[n][s]);
  }
  if (total === 0) return { total: 0, fwd, bwd };
  for (let s = 0; s < NS; s++) bwd[n][s] = L.accept[s] ? 1 : 0;
  for (let i = n - 1; i >= 0; i--) {
    const bi = bwd[i];
    const bn = bwd[i + 1];
    const c = st[i];
    const aE = c !== FILLED;
    const aF = c !== EMPTY;
    for (let s = 0; s < NS; s++) {
      let sum = 0;
      if (aE) {
        const t = tr[s * 2];
        if (t >= 0) sum += bn[t];
      }
      if (aF) {
        const t = tr[s * 2 + 1];
        if (t >= 0) sum += bn[t];
      }
      bi[s] = Math.min(COUNT_CAP, sum);
    }
  }
  return { total, fwd, bwd };
}

// ---------------------------------------------------------------------------
// Placement enumeration for one line: list up to `limit` completions of the
// line (each an array of FILLED/EMPTY, one entry per cell) consistent with
// the clue and the current cell states. Walks the same automaton as the
// counting DP, using the forward/backward count tables from lineCount: a
// prefix state is only entered when some counted completion passes through
// it, and a move is only taken when the target state can still reach an
// accepting state — so only valid placements are ever generated (no
// generate-and-filter over raw combinations).
// ---------------------------------------------------------------------------
function linePlacements(L, st, fwd, bwd, limit) {
  const n = st.length;
  const out = [];
  const cur = new Int8Array(n);
  function walk(i, s) {
    if (out.length >= limit) return;
    if (i === n) {
      if (L.accept[s]) out.push(Array.from(cur));
      return;
    }
    const c = st[i];
    const bn = bwd[i + 1];
    if (c !== FILLED) {
      const t = L.trans[s * 2];
      if (t >= 0 && fwd[i][s] > 0 && bn[t] > 0) {
        cur[i] = EMPTY;
        walk(i + 1, t);
        if (out.length >= limit) return;
      }
    }
    if (c !== EMPTY) {
      const t = L.trans[s * 2 + 1];
      if (t >= 0 && fwd[i][s] > 0 && bn[t] > 0) {
        cur[i] = FILLED;
        walk(i + 1, t);
      }
    }
  }
  walk(0, 0);
  return out;
}

// ---------------------------------------------------------------------------
// Puzzle solver: propagation to fixpoint, then DFS with line-placement
// branching (single-cell branching as the fallback). Budgets are in work
// units only. Always returns a full grid; if the budget runs out, the
// returned grid is the most-complete one seen (with
// any remaining unknowns left as UNKNOWN, written out as '.').
// ---------------------------------------------------------------------------
function solvePuzzle(w, h, rowBlocks, colBlocks) {
  const area = w * h;
  const rowL = rowBlocks.map(buildLine);
  const colL = colBlocks.map(buildLine);
  const maxN = Math.max(w, h);

  const nodeCap = Math.floor(1000 + area * 1.5); // DFS nodes, scaled by area
  const lineCap = 12000 + area * 25; // total line solves per puzzle
  let nodes = 0;
  let lineOps = 0;
  let budgetOut = false;
  // Starvation mode (shared set budget spent, checked here at entry and at
  // every dfs entry): propagation still runs, but no branching happens, so
  // the puzzle's answer is its root-propagated best grid.
  let starved = GLOBAL.lineOps > GLOBAL.cap;

  // Charge one line solve / counting call against BOTH the per-puzzle line
  // budget and the shared set budget. Returns true when the per-puzzle
  // budget is spent (hard abort). Spending the shared budget only flips
  // starvation mode — it never aborts a propagation mid-flight.
  function chargeLine() {
    lineOps++;
    if (++GLOBAL.lineOps > GLOBAL.cap) starved = true;
    return lineOps > lineCap;
  }

  const best = new Int8Array(area);
  let bestUnknown = area + 1;

  const lineSt = new Int8Array(maxN);
  const possF = new Uint8Array(maxN);
  const possE = new Uint8Array(maxN);

  // Scratch state-rows for the deduction DP, allocated once per puzzle and
  // reused by every line solve: (maxN + 1) rows, each as wide as the largest
  // line automaton in this puzzle.
  let maxNS = 0;
  for (const L of rowL) if (L.numStates > maxNS) maxNS = L.numStates;
  for (const L of colL) if (L.numStates > maxNS) maxNS = L.numStates;
  const dpFwd = [];
  const dpBwd = [];
  for (let i = 0; i <= maxN; i++) {
    dpFwd.push(new Uint8Array(maxNS));
    dpBwd.push(new Uint8Array(maxNS));
  }

  // Propagation work queues, allocated once per puzzle and reused by every
  // propagate() call (which always drains both queues fully before returning
  // true, and clears any leftovers defensively at entry).
  const rowQ = [];
  const colQ = [];
  const rowIn = new Uint8Array(h);
  const colIn = new Uint8Array(w);

  // Propagate line deductions until fixpoint. Mutates g. Returns false on
  // contradiction (or if the line-solve budget is exhausted).
  // Seeded incremental propagation:
  //   seedR >= 0, seedC >= 0 -> only row seedR and column seedC (the lines
  //     through the cell that just changed) are queued initially.
  //   seedC === -3 -> row seedR was just fully assigned by a placement
  //     branch: queue row seedR plus every column.
  //   seedR === -3 -> column seedC was just fully assigned by a placement
  //     branch: queue column seedC plus every row.
  //   otherwise (the root call, seedR === -1) -> all lines are queued.
  // In every case the cascade then queues crossing lines as cells change.
  function propagate(g, seedR, seedC) {
    // Clear any leftovers from an early (contradiction / budget) return.
    rowQ.length = 0;
    colQ.length = 0;
    rowIn.fill(0);
    colIn.fill(0);
    if (seedC === -3) {
      rowQ.push(seedR);
      rowIn[seedR] = 1;
      for (let c = 0; c < w; c++) {
        colQ.push(c);
        colIn[c] = 1;
      }
    } else if (seedR === -3) {
      colQ.push(seedC);
      colIn[seedC] = 1;
      for (let r = 0; r < h; r++) {
        rowQ.push(r);
        rowIn[r] = 1;
      }
    } else if (seedR >= 0) {
      rowQ.push(seedR);
      rowIn[seedR] = 1;
      colQ.push(seedC);
      colIn[seedC] = 1;
    } else {
      for (let r = 0; r < h; r++) {
        rowQ.push(r);
        rowIn[r] = 1;
      }
      for (let c = 0; c < w; c++) {
        colQ.push(c);
        colIn[c] = 1;
      }
    }
    while (rowQ.length > 0 || colQ.length > 0) {
      while (rowQ.length > 0) {
        const r = rowQ.pop();
        rowIn[r] = 0;
        if (chargeLine()) {
          budgetOut = true;
          return false;
        }
        for (let c = 0; c < w; c++) lineSt[c] = g[r * w + c];
        if (!lineAnalyze(rowL[r], lineSt.subarray(0, w), possF, possE, dpFwd, dpBwd)) {
          return false;
        }
        for (let c = 0; c < w; c++) {
          const cur = lineSt[c];
          let nv = cur;
          if (possF[c] && !possE[c]) nv = FILLED;
          else if (possE[c] && !possF[c]) nv = EMPTY;
          if (nv !== cur) {
            g[r * w + c] = nv;
            if (!colIn[c]) {
              colIn[c] = 1;
              colQ.push(c);
            }
          }
        }
      }
      while (colQ.length > 0) {
        const c = colQ.pop();
        colIn[c] = 0;
        if (chargeLine()) {
          budgetOut = true;
          return false;
        }
        for (let r = 0; r < h; r++) lineSt[r] = g[r * w + c];
        if (!lineAnalyze(colL[c], lineSt.subarray(0, h), possF, possE, dpFwd, dpBwd)) {
          return false;
        }
        for (let r = 0; r < h; r++) {
          const cur = lineSt[r];
          let nv = cur;
          if (possF[r] && !possE[r]) nv = FILLED;
          else if (possE[r] && !possF[r]) nv = EMPTY;
          if (nv !== cur) {
            g[r * w + c] = nv;
            if (!rowIn[r]) {
              rowIn[r] = 1;
              rowQ.push(r);
            }
          }
        }
      }
    }
    return true;
  }

  function countUnknown(g) {
    let u = 0;
    for (let i = 0; i < area; i++) if (g[i] === UNKNOWN) u++;
    return u;
  }

  // Extract line (isRow, idx) of g into lineSt; returns its unknown count.
  function extractLine(g, isRow, idx, n) {
    let u = 0;
    if (isRow) {
      for (let i = 0; i < n; i++) {
        const v = g[idx * w + i];
        lineSt[i] = v;
        if (v === UNKNOWN) u++;
      }
    } else {
      for (let i = 0; i < n; i++) {
        const v = g[i * w + idx];
        lineSt[i] = v;
        if (v === UNKNOWN) u++;
      }
    }
    return u;
  }

  function dfs(g, depth, seedR, seedC) {
    if (budgetOut) return null;
    if (GLOBAL.lineOps > GLOBAL.cap) starved = true;
    if (starved && depth > 0) return null; // starvation: no search below root
    if (!propagate(g, seedR, seedC)) return null;
    const u = countUnknown(g);
    if (u < bestUnknown) {
      bestUnknown = u;
      best.set(g);
    }
    if (u === 0) return g;
    if (starved) return null; // root propagation only; best grid is the answer
    if (nodes >= nodeCap || depth > 2000) {
      budgetOut = true;
      return null;
    }
    nodes++;

    // --- Line-placement branching -----------------------------------------
    // Find the line (row or column) whose surviving placements, counted
    // exactly by the counting DP, number between 2 and 40 inclusive, and
    // branch over those placements — each child gets the whole line
    // assigned, so propagation cascades across every crossing line at once.
    // The counting DP is the expensive part, so it is NOT run on every
    // candidate: a cheap unknown-count scan first collects the lines with
    // 1..30 unknown cells, they are sorted by unknown count ascending, and
    // the counting DP runs on at most the first 12 of them. The count of
    // the line that is actually chosen is always exact. Falls through to
    // single-cell branching below when no evaluated line qualifies.
    let branchLine = null; // { isRow, idx, res }
    let branchCount = Infinity;
    const cand = [];
    for (let pass = 0; pass < 2; pass++) {
      const isRow = pass === 0;
      const nLines = isRow ? h : w;
      const n = isRow ? w : h;
      for (let idx = 0; idx < nLines; idx++) {
        const lu = extractLine(g, isRow, idx, n);
        if (lu >= 1 && lu <= 30) cand.push({ isRow, idx, lu });
      }
    }
    cand.sort((a, b) => a.lu - b.lu);
    const evalN = Math.min(cand.length, 12);
    for (let ci = 0; ci < evalN; ci++) {
      const cnd = cand[ci];
      const n = cnd.isRow ? w : h;
      extractLine(g, cnd.isRow, cnd.idx, n);
      if (chargeLine()) {
        budgetOut = true;
        return null;
      }
      const Lc = cnd.isRow ? rowL[cnd.idx] : colL[cnd.idx];
      const res = lineCount(Lc, lineSt.subarray(0, n));
      if (res.total === 0) return null; // contradiction
      if (res.total >= 2 && res.total <= 40 && res.total < branchCount) {
        branchCount = res.total;
        branchLine = { isRow: cnd.isRow, idx: cnd.idx, res };
        if (branchCount === 2) break; // cannot do better
      }
    }
    if (branchLine) {
      const n = branchLine.isRow ? w : h;
      const Lc = branchLine.isRow ? rowL[branchLine.idx] : colL[branchLine.idx];
      extractLine(g, branchLine.isRow, branchLine.idx, n);
      const placements = linePlacements(
        Lc,
        lineSt.subarray(0, n),
        branchLine.res.fwd,
        branchLine.res.bwd,
        40
      );
      for (const pl of placements) {
        const child = g.slice();
        let solved;
        if (branchLine.isRow) {
          const r = branchLine.idx;
          for (let i = 0; i < n; i++) child[r * w + i] = pl[i];
          solved = dfs(child, depth + 1, r, -3);
        } else {
          const c = branchLine.idx;
          for (let i = 0; i < n; i++) child[i * w + c] = pl[i];
          solved = dfs(child, depth + 1, -3, c);
        }
        if (solved) return solved;
        if (budgetOut) return null;
      }
      return null;
    }

    // --- Single-cell branching (fallback) ---------------------------------
    // Pick the single most constrained line (fewest unknown cells; rows win
    // ties) and run the counting DP on that line only — at most one counting
    // call per DFS node, and only on a line that still has unknown cells.
    // Then branch on that line's most balanced unknown cell.
    let minU = Infinity;
    for (let r = 0; r < h; r++) {
      const lu = extractLine(g, true, r, w);
      if (lu > 0 && lu < minU) minU = lu;
    }
    for (let c = 0; c < w; c++) {
      const lu = extractLine(g, false, c, h);
      if (lu > 0 && lu < minU) minU = lu;
    }

    let chosen = null; // { isRow, idx, res }
    for (let r = 0; r < h && !chosen; r++) {
      const lu = extractLine(g, true, r, w);
      if (lu > 0 && lu === minU) chosen = { isRow: true, idx: r, res: null };
    }
    for (let c = 0; c < w && !chosen; c++) {
      const lu = extractLine(g, false, c, h);
      if (lu > 0 && lu === minU) chosen = { isRow: false, idx: c, res: null };
    }
    if (chosen) {
      if (chargeLine()) {
        budgetOut = true;
        return null;
      }
      const Lc = chosen.isRow ? rowL[chosen.idx] : colL[chosen.idx];
      const nc = chosen.isRow ? w : h;
      extractLine(g, chosen.isRow, chosen.idx, nc);
      chosen.res = lineCount(Lc, lineSt.subarray(0, nc));
      if (chosen.res.total === 0) return null; // contradiction
    }

    let gridIdx = -1;
    let order = [FILLED, EMPTY];
    if (chosen) {
      const L = chosen.isRow ? rowL[chosen.idx] : colL[chosen.idx];
      const n = chosen.isRow ? w : h;
      extractLine(g, chosen.isRow, chosen.idx, n);
      const fwd = chosen.res.fwd;
      const bwd = chosen.res.bwd;
      let cellPos = -1;
      let cellFirst = FILLED;
      let bestScore = -1;
      for (let i = 0; i < n; i++) {
        if (lineSt[i] !== UNKNOWN) continue;
        let fW = 0;
        let eW = 0;
        const fi = fwd[i];
        const bn = bwd[i + 1];
        for (let s = 0; s < L.numStates; s++) {
          const fc = fi[s];
          if (!fc) continue;
          const tf = L.trans[s * 2 + 1];
          if (tf >= 0) fW = Math.min(COUNT_CAP, fW + fc * bn[tf]);
          const te = L.trans[s * 2];
          if (te >= 0) eW = Math.min(COUNT_CAP, eW + fc * bn[te]);
        }
        const score = Math.min(fW, eW);
        if (score > bestScore) {
          bestScore = score;
          cellPos = i;
          cellFirst = fW >= eW ? FILLED : EMPTY;
        }
      }
      if (cellPos >= 0) {
        gridIdx = chosen.isRow
          ? chosen.idx * w + cellPos
          : cellPos * w + chosen.idx;
        order = cellFirst === FILLED ? [FILLED, EMPTY] : [EMPTY, FILLED];
      }
    }
    if (gridIdx < 0) {
      // Fallback (should not happen after a clean propagation): branch on
      // the first unknown cell, filled first.
      for (let i = 0; i < area; i++) {
        if (g[i] === UNKNOWN) {
          gridIdx = i;
          break;
        }
      }
      if (gridIdx < 0) return null;
    }

    const seedRow = Math.floor(gridIdx / w);
    const seedCol = gridIdx % w;
    for (const v of order) {
      const child = g.slice();
      child[gridIdx] = v;
      const solved = dfs(child, depth + 1, seedRow, seedCol);
      if (solved) return solved;
      if (budgetOut) return null;
    }
    return null;
  }

  const root = new Int8Array(area);
  const solved = dfs(root, 0, -1, -1);
  return solved || best;
}

// ---------------------------------------------------------------------------
// Puzzle file parsing.
// Format: "<width> <height>", then <height> row-clue lines, then <width>
// column-clue lines. A clue line is block lengths separated by spaces; "0"
// (or an empty line) means no filled cells.
// ---------------------------------------------------------------------------
function parseClue(line) {
  const t = (line == null ? "" : String(line)).trim();
  if (t === "") return [];
  const out = [];
  for (const part of t.split(/\s+/)) {
    const v = Number(part);
    if (Number.isFinite(v) && v > 0) out.push(v);
  }
  return out;
}

function parsePuzzle(text) {
  const raw = String(text).split("\n");
  let p = 0;
  while (p < raw.length && raw[p].trim() === "") p++;
  const dims = raw[p++].trim().split(/\s+/).map(Number);
  const w = dims[0];
  const h = dims[1];
  const rows = [];
  const cols = [];
  for (let i = 0; i < h; i++) rows.push(parseClue(raw[p++]));
  for (let i = 0; i < w; i++) cols.push(parseClue(raw[p++]));
  return { w, h, rows, cols };
}

// ---------------------------------------------------------------------------
// Main: solve every puzzle directory, always writing a formatted solution.
// ---------------------------------------------------------------------------
function main() {
  const inDir = process.env.MAKEFUN_INPUT_DIR ?? "/input";
  const outDir = process.env.MAKEFUN_OUTPUT_DIR ?? "/output";
  let ids = [];
  try {
    ids = fs
      .readdirSync(inDir, { withFileTypes: true })
      .filter((e) => e.isDirectory())
      .map((e) => e.name)
      .sort();
  } catch {
    return;
  }
  for (const id of ids) {
    let pz = null;
    try {
      const text = fs.readFileSync(path.join(inDir, id, "puzzle.txt"), "utf8");
      pz = parsePuzzle(text);
    } catch {
      continue; // cannot even learn the dimensions; nothing writable
    }
    if (!pz || !(pz.w > 0) || !(pz.h > 0)) continue;
    let grid;
    try {
      grid = solvePuzzle(pz.w, pz.h, pz.rows, pz.cols);
    } catch {
      grid = new Int8Array(pz.w * pz.h); // all unknown -> all '.'
    }
    let out = "";
    for (let r = 0; r < pz.h; r++) {
      let line = "";
      for (let c = 0; c < pz.w; c++) {
        line += grid[r * pz.w + c] === FILLED ? "#" : ".";
      }
      out += line + "\n";
    }
    const dir = path.join(outDir, id);
    fs.mkdirSync(dir, { recursive: true });
    fs.writeFileSync(path.join(dir, "solution.txt"), out);
  }
}

main();
