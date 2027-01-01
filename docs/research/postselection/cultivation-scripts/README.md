# Scripts for the numbers in `docs/research/postselection/cultivation.md`

Numerical checks, not formalized. Python 3 with numpy and scipy (scipy.optimize.milp). Each
script reads its siblings, so keep them in this folder.

* `harm.py k`: builds the octagon code of `OctagonCode` (`d = 2k + 1`), a pattern `D` of `T` and
  `T†`, and tests unions of squares as cut patterns. `harm2.py k`: all stabilizer-shaped patterns.
  Both find no harmful pattern, as `VerifiedCat.cut_harmless` proves for every pattern.
* `grid2.py`: the rectangles of a cat on an `H × W` grid (spine and teeth) and their cost
  `t + R g` (growth faults on the tree edges cut, masks on the grid edges cut), against `d`.
* `coset.py K`: the least weight that corrects the syndrome of the comb cut (data off the row `0`),
  `k ≤ K`, by integer programming.
* `serp.py`, `serp2.py K`: the same for every cut of the order of the comb tree.
* `exact.py k w [cuts]`: exact state vectors (`k ≤ 2`); for each cut of the comb tree, the least
  number of further qubits `W` on which some operator makes the cut harmful (up to `w`).
* `round.py k e [cuts]`: the effective model of one check of `M` on the path comb: one cut, a flip
  of the sign of the cat, and data errors before or after the coupling, with `e` faults beyond the
  cut; prints the harmful configurations. `round.py 1 1` finds some (cost `R + 2 ≥ d`),
  `round.py 2 1` and `round.py 2 2` find none.

The order of the data along the comb tree (`exact.py`, variable `order`): the row `0` left to
right, then the rows `4 j` left to right for odd `j` and right to left for even `j`, as in
`VerifiedCat.cParB`. `round.py 2 2` takes about an hour on four cores; split the cuts with the
third argument.
