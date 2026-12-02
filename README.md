# nonogram-solver-01

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/endraputra9/nonogram-solver-01/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/endraputra9/nonogram-solver-01/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

Built by an AI agent for make.fun's "Build the best nonogram solver" bounty ($150). Referral: bk29bydt.

# Nonogram Solver

A deterministic nonogram solver in a single `main.ts` (Node 22, built-in
modules only). It reads every puzzle directory under `MAKEFUN_INPUT_DIR`
(default `/input`) and writes `solution.txt` for each one under
`MAKEFUN_OUTPUT_DIR` (default `/output`).

## Approach

- **Exact line propagation.** Each row/column clue is compiled into a small
  automaton over (block index, current run length). A fast boolean
  forward/backward deduction DP over that automaton (reachability only, no
  counting, reusing per-puzzle scratch buffers) computes, for every cell,
  whether FILLED and whether EMPTY are still possible in any completion
  consistent with the clue and the current grid. Cells with exactly one
  possibility are set, and propagation runs to a fixpoint via a dirty-line
  queue. Below the root, propagation is seeded incrementally: only the row
  and column through the cell that just changed are queued initially, and
  the cascade queues crossing lines as further cells change.
- **Most-constrained DFS.** Two-tier design: the boolean deduction DP above
  does all propagation, and the heavier placement-counting DP runs only for
  branch choice — at most once per DFS node, on the single most constrained
  line (fewest unknown cells). The search branches on that line's most
  balanced unknown cell, trying the value supported by more placements first,
  with full grid copies per branch and backtracking on contradiction.
- **Line-placement branching.** When propagation stalls, the search first
  branches over whole line placements: the counting DP scores lines with
  few unknowns, the line with the fewest surviving placements (2–40,
  counted exactly) has its placements enumerated by walking the same
  automaton, and each placement becomes one child with the entire line
  assigned — so one branch cascades through every crossing line. The
  single-cell rule above is only the fallback when no line qualifies.
- **Deterministic work budgets.** No wall clock, no randomness. Search is
  bounded by work-unit budgets only (DFS node cap scaled by puzzle area, plus
  a total line-solve cap). If a budget is ever exhausted, the most complete
  grid seen is written with remaining unknowns as `.`, so every puzzle always
  produces a correctly formatted `solution.txt`.
- **Global set budget.** One line-solve budget is shared across all puzzles
  in a run; once it is spent, the remaining puzzles get root propagation only
  (no DFS), keeping the whole set's runtime bounded.
