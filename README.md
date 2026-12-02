# Nonogram Solver

An original nonogram (paint-by-numbers) solver written for make.fun's
**"Build the best nonogram solver, 2 December 2026"** bounty ($150 in USDC).

## How it works

One self-contained program, `main.ts` (Node 22, no dependencies, no
network). It reads `/input/<id>/puzzle.txt` for each of the 10 puzzles
and writes `/output/<id>/solution.txt` (`#` filled, `.` empty).

The solver combines four techniques, all implemented from scratch:

1. **Exact line solving by dynamic programming.** For each row and
   column, forward/backward feasibility tables over the block placements
   yield every forced cell — without enumerating placements. Iterated to
   a fixed point over rows and columns.
2. **Full probing.** At the root, every unknown cell is tried both ways
   with propagation; a contradiction forces the other value. Repeated
   while it keeps forcing cells. This is what cracks the medium puzzles:
   forcing a few cells unlocks a cascade that resolves almost the whole
   grid.
3. **Placement branching.** The search branches over the placements of
   the line with the fewest placements (counted by DP, capped — a line
   is only used when its count is exact, so the solution can never be
   pruned away). A whole-line assignment propagates far harder than a
   single-cell guess. Falls back to single-cell branching on the most
   constrained line when no line has few placements.
4. **Single-line probing** at shallow search depths (try both values of
   each unknown cell of the most constrained line).

## Determinism and budgets

The search is budgeted by counted work, never by the wall clock: a
per-puzzle cap on line solves (150,000) and on search nodes (3,000),
plus a cap on probing trials. No clock, environment, or outside file is
read (beyond the input/output directories the kit's starter uses), so
two executions produce byte-identical output. A puzzle that exhausts
its budget is answered with its best-effort propagated grid, always in
the required format.

## Practice result

Graded with the kit's `grade-local` (`--driver process`) on the
practice set:

| | Score |
|---|---|
| This solver | **600,000** (6 of 10 puzzles solved: i001–i006) |
| House baseline (line-guess 1.0.0) | 200,000 (2 of 10) |

Runtime on the practice set: ~14 s for the whole set (wall budget 60 s).
The four largest puzzles (60–70 a side, ~50% density) are not solved:
after propagation almost no cell is forced and probing stalls, so the
search cannot finish them inside the work budget.

## Method notes

The line DP, the placement counter/enumerator, the propagator, the
probing and the search were all written for this entry. The public
solvers named in the bounty rules (nonosolve, pbnsolve, LalaFrogKK)
were used only as background on technique (line solving + probing +
backtracking); no code was copied or ported. The line solver was
verified against a brute-force placement enumerator on 20,000 random
lines with zero mismatches.
