# T-type distillation near the octahedron facet: notes

Literature (abstracts and parts of the text read; passages marked "summary" were not read verbatim).

## What is known

* Bravyi–Kitaev, [quant-ph/0403025](https://arxiv.org/abs/quant-ph/0403025): five-qubit code
  distills T-type states for fidelity `F_T > [½(1 + √(3/7))]^{1/2} ≈ 0.910` (Thm 2), equivalently
  noise `ε < (7 − √21)/14 ≈ 0.1727`; the octahedron facet is at `F ≈ 0.888`
  (`ε ≈ 0.2113`). They call their schemes "probably not optimal".
* Reichardt, [quant-ph/0411036](https://arxiv.org/abs/quant-ph/0411036): tight threshold in the
  H (edge) direction; "It remains open whether there is also a tight separation in the so-called
  T direction." [quant-ph/0608085](https://arxiv.org/abs/quant-ph/0608085): "No distillation upper
  bounds are known beyond those given by the Gottesman-Knill theorem."
* Campbell–Browne, [0908.0838](https://arxiv.org/abs/0908.0838): every useful protocol is bounded
  by a stabilizer reduction (project copies onto a code, decode). [0908.0836](https://arxiv.org/abs/0908.0836)
  (PRL 104, 030503): for every finite `n` there are undistillable states outside the octahedron
  above the faces (T axis included), and "the theorem does not rule out infinite cases from
  attaining a tight threshold."
* Rall, [1702.06990](https://arxiv.org/abs/1702.06990): signed weight enumerators describe T-type
  distillation completely; "tight magic state distillation of |T> states is impossible using only
  a single code"; an infinite family reaching the facet "will be challenging".
* Kalra–Prakash, [2501.10163](https://arxiv.org/abs/2501.10163): exhaustive search of
  `[[n,1]]` codes with transversal order-3 Clifford for `n < 20`: nothing beats 0.1727;
  hypothetical enumerators for `23 ≤ n ≤ 35` would (existence open, see `bound_magic.md`).
* Heinrich–Gross, [1807.10296](https://arxiv.org/abs/1807.10296): robustness of magic; no
  statement on the facet question found. Zurel et al. [2603.18560](https://arxiv.org/abs/2603.18560)
  (abstract only): quantum quadratic-residue codes distill T states with a non-trivial threshold.

Open: whether T-type states arbitrarily close to the facet are distillable by some sequence of
protocols (infinite families), or whether a fixed region above the facet is undistillable by
every protocol. Settled: no single finite protocol reaches the facet (Campbell–Browne, Rall).

## A precise question and a first attempt

Question: for each `n`, give a certified upper bound `τ_n < ε_facet` on the threshold of every
`[[n,1]]` code with transversal order-3 Clifford (Kalra–Prakash formula, M3 sign sector), with
`τ_n` explicit, and decide whether `τ_n → ε_facet`.

Attempt: for fixed `ε₀` the condition "the code improves at `ε₀`" is linear in the stabilizer
enumerator `A` (`M(ε₀) < 2ε₀ N(ε₀)`, `B` linear in `A` by MacWilliams), so its infeasibility
together with `A, B, B − A ≥ 0`, `A_0 = 1`, `A_2 = 0`, `B_1 = 0` would be a Farkas certificate,
checkable in Lean as one rational identity. Result: the relaxation is too weak. It is feasible
for `n = 5` even at `ε₀ = 0.21`, although the only `[[5,1]]` M3 code stops at 0.1727; the
"infeasible" answers for `n ≥ 29` come with coefficients of size `4^n` and are not trustworthy
in floating point. Integrality and the Gleason-ring parametrization (Kalra–Prakash Thm 3) would
have to be added, which turns the LP into their integer search.

## Estimate

A Lean certificate for one fixed `n` and `ε₀` (rational Farkas multipliers, polynomial identity
in the enumerator) would be about 200–400 lines on top of the library's distillation files, once
a valid relaxation is found; none is found here. No Lean was written for this question.
