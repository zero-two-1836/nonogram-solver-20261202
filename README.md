[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/zero-two-1836/nonogram-solver-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/zero-two-1836/nonogram-solver-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram Solver

A nonogram (paint-by-numbers) solver written from scratch for the make.fun
competition `nonogram-solver-01-run-20261202`. One program, `main.ts`, answers
all 10 instances of a set in a single run, well inside the 60-second budget,
and writes byte-identical output on every run.

## How it works

1. **Exact line propagation.** For each row and column, a dynamic program
   over its clue blocks finds every cell that is the same in all placements
   consistent with the cells already known, and fixes those cells. This is
   repeated to a fixed point. The line solver also counts placements, which
   the search uses to pick the most constrained line.
2. **Batched probing.** When propagation stalls, every unknown cell is tried
   both ways with a full propagation on a copy. When one value contradicts,
   the other is forced. All forcings found in one pass are applied together,
   then propagation runs again. Probing is what cracks the large random
   puzzles, where line solving alone resolves almost nothing.
3. **Deterministic backtracking.** If probing stalls, the search branches on
   the placements of the most constrained unknown line (or, when a line has
   too many placements, on a single cell of it), propagating after each
   choice and backtracking on contradiction.
4. **Deterministic work budget.** The search is cut off by a work budget
   shared across all 10 instances — never by the wall clock, never by
   randomness — so two executions write byte-identical output. A per-instance
   cap and a reserve per remaining instance keep one hard puzzle from
   starving the rest of the set. An unsolved puzzle still gets a valid-format
   answer (its best partial grid, unknowns written as empty).

Only Node.js built-ins are used; there is nothing to install. Plain
JavaScript in a `.ts` file, which Node 22 runs as-is.

## Run it locally on the practice set

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

This writes `out/i001/solution.txt` … `out/i010/solution.txt`, one line per
row, `#` for a filled cell and `.` for an empty one.

## Practice results

On the kit's practice set the solver answers 6 of 10 instances (i001–i006),
for a score of 600,000 out of 1,000,000, in about 14 seconds for the whole
set. The four 60–70-a-side instances are left unsolved: their random dense
clues leave propagation with almost nothing to hold on to, and probing does
not force enough cells there within the work budget.

## License

MIT — see `LICENSE`.
