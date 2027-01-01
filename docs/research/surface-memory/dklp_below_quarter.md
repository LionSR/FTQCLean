# Can the rigorous toric ML-threshold bound be pushed below 1/4? (paper only, time-boxed)

Context: `Toric.succProb_le_three_quarters` (`FTQCLean/Codes/Quantum/Toric/MLThreshold.lean`) proves
`P_fail ≥ 1/4` for every `L ≥ 2`, every `p ∈ [1/4, 3/4]` and every decoder. The ingredients are an
erasure genie (BSC(p) = BEC(2p) with random fill), self-duality counting, and degradation.

**Verdict: no.** None of the decompositions tried gives an explicit constant below 1/4 at every `L`.
Each one has its threshold at exactly the percolation threshold of a coarse-grained square lattice,
whose bond probability is at most `2p`. Details follow.

## The general method and its constraint

Write the error law as a mixture `P = Σ_j w_j ν_j + rest`, where each `ν_j` is invariant under
translation by a nontrivial logical `ℓ_j`. Then every decoder fails with probability at least
`½ Σ_j w_j`; this is the pairing argument of `CosetDecoding.two_mul_sum_succ_le`.

Invariance under `ℓ` forces flip probability exactly 1/2 at every qubit of `supp ℓ`. So the
"touched" set of an invariant component contains a nontrivial cycle, and each qubit is touched with
probability at most `2p`.

* **Coordinate erasures.** Components uniform on `F(E)`. The decomposition of the product law
  BSC(p) is unique by Möbius inversion: it is BEC(2p). For `p < 1/4` this is subcritical bond
  percolation, so `P(E ⊇ nontrivial cycle) → 0` as `L → ∞`. The route is tight at 1/4.
* **Linked blocks.** Components uniform on `a + span(1_B)` for a fixed partition into blocks `B`.
  The invariant mass per block is `q_k(p) = 2·P(Bin(k,p) > k/2) + P(Bin(k,p) = k/2)`:
  * `q_1 = q_2 = 2p`;
  * `q_3 = 6p² − 4p³`, which is 0.3125 at `p = 1/4`;
  * `q_4(1/4) = 0.3125`.

  A nontrivial cycle in `span` must be a union of whole linked blocks. For pairs:
  * Straight dimers give two interleaved coarse square lattices with bond probability `2p`, so the
    threshold is again `p = 1/4`. Self-duality counting gives `≥ 1/2` exactly there and nowhere
    below.
  * Pairings with a "forced" middle vertex (corner pairs) produce chains of length ≥ 2, i.e. bond
    probability `(2p)^m` with `m ≥ 2`, which is worse.
  * An Euler count shows that chains of length 1 force the checkerboard pairing, which is the
    straight-dimer case.
* **Mixtures** of erasure (rate `2p₁`) and dimer linking (rate `2p₂`), with
  `1−2p = (1−2p₁)(1−2p₂)`. On the coarse lattice the bond probability is
  `1 − (1−2p)(2 − x)`, `x = 1−2p₁`. It is maximized at `p₁ = 0`, the pure dimer case, so the coarse
  bond probability is still at most `2p`. Turning paths that use fine erasures do not help either:
  * Monte Carlo (`dklp_below_quarter/mix.py`, exact F₂ test of whether the span contains a
    nontrivial cycle) gives, for `L = 12 → 24`:

    | `p` | `f = 0` | `f = ½` | `f = 1` |
    |---|---|---|---|
    | 0.23 | 0.34 → 0.14 | 0.34 → 0.20 | 0.60 → 0.41 |
    | 0.21 | 0.13 → 0.03 | 0.16 → 0.01 | 0.38 → 0.10 |

    `f` is the share of the noise put into dimer links. Every column decays with `L` below 1/4.
  * At `p = 1/4`, all three columns stay at or above 0.6.

## Why a better constant would be a new rigorous result

In the scenario the coordinator asked about, a lower bound on ML failure that is uniform in `L`
at some `p* < 1/4` would be a rigorous statement that the Nishimori-line ±J RBIM has no order at
`p*`. The best rigorous statements found (literature check in `dklp_nishimori_plan.md`) are 0.293
for order and nothing explicit for decoding.

Route (b) of the coordinator's suggestion, plaquette- or star-correlated erasures, fails for a
concrete reason. The block constructions above are the "structured erasure" family. Their invariant
mass per qubit is at most `2p`. Their coarse graphs are planar 4-regular, so a percolation-free
proof needs an exact self-duality, which pins the coarse threshold at bond probability 1/2, i.e.
at `p = 1/4`. Beating 1/4 this way would need a coarse lattice with bond threshold below 1/2, plus
a percolation theorem for it; that is not a finite-`L` counting argument.

Not attempted: global, non-block decompositions. The optimal one is ML itself. Proving it good below
1/4 requires an understanding of the disordered phase that is not available rigorously.
