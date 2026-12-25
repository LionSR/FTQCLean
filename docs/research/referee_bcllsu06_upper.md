# Referee report: `bcllsu06-upper-bound.md` (commit caf51280)

This refereeing session (`claude/cubic-barrier-lean`) checked the paper proof of
`θ̃ ≤ (5 − 2√2)/8`, which with the Lean lower bound gives `θ̃ = (5 − 2√2)/8` for Buhrman et al.,
quant-ph/0604141v2, §5. I checked every step by hand and ran independent numerics. The script is
in the scratchpad and not committed.

## Verdicts

| part | verdict |
|---|---|
| (a) definitions: BCLLSU against the library | **no error** |
| (b) `Φ_G` CP for `G ⪰ 0`, TP for `tr G = 1`, `τ = (1, −iX, −iY, −iZ)` | **no error** |
| (c) the 48 binary-octahedral quaternions are Clifford unitaries | **no error** |
| (d) the two-cell certificate | **no error** |
| (e) Jensen, `M − h² qqᵀ ⪰ 0` | **no error** |
| consistency with the lower bound's `U₀` | **consistent** |

No error. The note proves `θ̃ = (5 − 2√2)/8`.

## (a) Definitions

* `WorstCaseNoise.lean` quotes BCLLSU §5 verbatim: "θ̃ = sup_{U∈SU(2)} p_U, where p_U is the
  infimum of all p such that there is a completely positive trace-preserving 1-qubit quantum
  operation E_U with … U′ : ρ ↦ (1 − p)UρU* + pE_U(ρ) becomes a probabilistic mixture of
  Clifford operation."
* The library's definitions encode exactly this:
  * `admissible U = {p ∈ [0,1] | ∃ E, IsCPTP E ∧ IsCliffordMixture (noisy U p E)}`;
  * `pU = sInf admissible`;
  * `thetaTilde = sSup (pU '' SU(2))`.
* `IsCPTP` is a Kraus map that preserves the trace. `IsCliffordMixture` is a finite convex
  combination of `Ad_V` with `V ∈ Clifford (Fin 1)`.
* The note's Step 2 produces exactly such an `E`, Kraus with `K_k = Σ_j B_{kj} τ_j`, and such a
  mixture at `p = 1 − h² ∈ [0, 1]`, for every `U ∈ SU(2)`.
* Every `U ∈ SU(2)` is `U_q = q₀ − i q·σ` with `q` a real unit vector. So `pU U ≤ 1 − h²` for
  all `U`, and `thetaTilde ≤ 1 − h²`. The image is bounded above and nonempty, as `sSup` needs.

## (b) `Φ_G`

* **CP.** With `G = BᵀB`, `B` real, `Σ_k K_k ρ K_k† = Σ_{jl} (BᵀB)_{jl} τ_j ρ τ_l†`.
* **TP.** `τ_l†τ_j + τ_j†τ_l = 2δ_{jl}·1`. I checked all 16 pairs, by hand and numerically; for
  example `(iX)(−iY) + (iY)(−iX) = XY + YX = 0`. For symmetric `G`,
  `Σ G_{jl} τ_l†τ_j = tr G · 1`.
* `Ad_q = Φ_{qqᵀ}`, and `Φ` is linear in `G`.

## (c) The 48 quaternions

* Numerically, each `U_v` maps `{X, Y, Z}` to `{±X, ±Y, ±Z}`, so it lies in the Pauli normalizer.
* Modulo phases they form 24 classes, the full one-qubit Clifford group modulo phases.
* By hand:
  * `±e_i` are the Paulis up to phase;
  * `(±1,±1,±1,±1)/2` are rotations by `2π/3` about the cube diagonals;
  * `(±e_i ± e_j)/√2` are rotations by `π/2` about the axes and by `π` about the edge axes.

## (d) The two-cell certificate

* **Coordinates.** Both reconstructions were checked by hand: `Σ c_i w_i = u` in each case.
* **Case `s ≤ 0`.** Put `a = u₁ + u₂ − u₀`. In the chamber, `s ≤ 0 ⟺ a ≥ u₃`, so
  `c₁, c₂ ≥ 0`. `c₃` and `c₄` are nonnegative by the ordering.
* **Case `s ≥ 0`.** `c = (s, 2u₃, √2(u₁−u₃), √2(u₂−u₃)) ≥ 0`.
* **Normal vectors.**
  * `|n_A|² = (2√2−2)² + 2(2−√2)² = 24 − 16√2`;
  * `|n_B|² = 1 + 2(√2−1)² + (3−2√2)² = 24 − 16√2`;
  * `1/h² = 16/(6+4√2) = 24 − 16√2`;
  * so `hΣc ≤ 1` by Cauchy–Schwarz.
* **Symmetry.** `V48` is invariant under all signed permutations of the coordinates, so the
  reduction to the chamber `u₀ ≥ u₁ ≥ u₂ ≥ u₃ ≥ 0` is valid. The certificate is mapped back by
  the inverse signed permutation.
* **Leftover weight.** `1 − hΣc` goes on `(w + (−w))/2`, with `±w ∈ V48`.
* **Numerics** on 20000 random unit `q`, my own implementation:
  * minimum coefficient `≥ 0`;
  * `max hΣc = 0.99994 ≤ 1`;
  * `Σ μ_v v = hq` exactly.

## (e) Jensen

* `xᵀMx = Σ μ_v (v·x)² ≥ (Σ μ_v v·x)² = h²(q·x)²`, because `μ` is a probability.
* `tr M = 1`, because every `v` is a unit vector, so `tr(M − h²qqᵀ) = 1 − h²`.
* Then `h² Ad_q + Φ_{M − h²qqᵀ} = Φ_M = Σ μ_v Ad_v`.
* Numerics: the smallest eigenvalue of `Q_E` is `≥ 0`, up to rounding, and the channel identity
  holds to `1.4·10⁻¹⁵` on random inputs.

## Consistency with `U₀`

* The library's `U₀ = 1/2 − (i/√2)X + (i/2)Z` has quaternion `q₀ = (1/2, 1/√2, 0, −1/2)`. I
  checked numerically that `U_{q₀}` equals it.
* Sorted absolute values: `(1/√2, 1/2, 1/2, 0) = h·n_A` exactly, since
  `(2√2−2)(2+√2)/4 = 1/√2` and `(2−√2)(2+√2)/4 = 1/2`.
* So `q₀` is a unit facet normal. The gauge bound `1 − 1/N(q₀)² = 1 − h²` meets the lower bound
  `le_pU_U₀` there, and `U₀` is a maximizer.

## Minor

* The facet count and inradius of the 288-cell are quoted from scipy and are not needed. I could
  not rerun them, because scipy is not installed here. The proof uses only the two-cell
  certificate, as the note says.
* The Lean plan of about 800 lines looks realistic. The `Tuple.sort` reduction can be replaced by
  an explicit case split over the 384 signed permutations acting on a chamber. Alternatively,
  prove the certificate for all `u` with a `max`-based selection.
