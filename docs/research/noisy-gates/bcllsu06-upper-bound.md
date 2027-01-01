# The matching upper bound θ̃ ≤ (5 − 2√2)/8 (paper proof)

Status: the equality is proved in Lean, as `Clifford.WorstCaseNoise.thetaTilde_eq`
(`FTQCLean/Clifford/NoisyGates/WorstCaseNoiseUpper.lean`).

This note gives a paper proof that the worst-case noise `θ̃` of Buhrman et al.
(arXiv:quant-ph/0604141v2, Section 5) satisfies `θ̃ ≤ (5 − 2√2)/8`. With
`Clifford.WorstCaseNoise.le_thetaTilde` this gives `θ̃ = (5 − 2√2)/8`. The certificate is
explicit and piecewise linear. The numerical checks are in
`docs/research/noisy-gates/bcllsu06-scripts/upper_bound_check.py`.

## Notation

- `h = (2 + √2)/4 = cos²(π/8)`, so `1 − h² = (5 − 2√2)/8`.
- `τ = (1, −iX, −iY, −iZ)`.
- Every `U ∈ SU(2)` is `U_q = Σ_j q_j τ_j` for a real unit vector `q ∈ ℝ⁴` (the quaternion of `U`).
- `Ad_q(ρ) = U_q ρ U_q†`.
- For a real symmetric 4×4 matrix `G`, `Φ_G(ρ) = Σ_{j,l} G_{jl} τ_j ρ τ_l†`. Then `Ad_q = Φ_{qqᵀ}`.
- If `G ⪰ 0` then `Φ_G` is completely positive: write `G = BᵀB` and use the Kraus operators
  `K_k = Σ_j B_{kj} τ_j`.
- `Σ_{j,l} G_{jl} τ_l†τ_j = tr(G)·1`, because `τ_l†τ_j + τ_j†τ_l = 2δ_{jl}`. So `Φ_G` is trace
  preserving when `tr G = 1`.

## The 48 Clifford quaternions

V48 consists of:
- the 8 vectors `±e_i`,
- the 16 vectors `(±1, ±1, ±1, ±1)/2`,
- the 24 vectors `(±e_i ± e_j)/√2`.

These are the binary octahedral group. For each `v ∈ V48`, `U_v` is a Clifford unitary, and
every Clifford unitary is a phase times some `U_v`; both were checked numerically. The set V48
is invariant under all permutations and sign changes of the four coordinates.

Its convex hull `K` is the disphenoidal 288-cell. It has 288 tetrahedral facets, all at distance
exactly `h` from the origin (scipy ConvexHull). So the inradius of `K` is `h`.

## Step 1: the covering, an explicit two-piece certificate

**Claim.** For every unit `u ∈ ℝ⁴`, `h·u ∈ K`.

**Reduction.** By the coordinate symmetries of V48, we may assume
`u₀ ≥ u₁ ≥ u₂ ≥ u₃ ≥ 0`. Exactly two facets meet this chamber. They are separated by the sign of
`s = u₀ − u₁ − u₂ + u₃`. In each case `u = Σ c_i w_i` with `c_i ≥ 0`.

**Case `s ≤ 0`.** The vertices are `w = (1,1,1,1)/2, (1,1,1,−1)/2, (1,1,0,0)/√2, (1,0,1,0)/√2`.
The coefficients are

`c = ((u₁+u₂−u₀)+u₃, (u₁+u₂−u₀)−u₃, √2(u₀−u₂), √2(u₀−u₁))`.

Their sum is `Σc = n_A·u` with `n_A = (2√2−2, 2−√2, 2−√2, 0)`.

**Case `s ≥ 0`.** The vertices are `w = e₀, (1,1,1,1)/2, (1,1,0,0)/√2, (1,0,1,0)/√2`. The
coefficients are

`c = (u₀−u₁−u₂+u₃, 2u₃, √2(u₁−u₃), √2(u₂−u₃))`.

Their sum is `Σc = n_B·u` with `n_B = (1, √2−1, √2−1, 3−2√2)`.

**Bound on the sum.** `|n_A|² = |n_B|² = 24 − 16√2 = 1/h²`, so `Σc ≤ 1/h` by Cauchy–Schwarz.
Hence `h·u = Σ (h c_i) w_i + (1 − hΣc_i)·0` is a convex combination of points of `K`, writing
`0 = (w + (−w))/2`.

## Step 2: from the covering to a decomposition

Let `U = U_q` and choose a probability `μ` on V48 with `Σ_v μ_v v = h q` (Step 1).

1. Put `M = Σ_v μ_v vvᵀ`.
2. For every `x`, Jensen gives `xᵀMx = Σ μ_v (v·x)² ≥ (Σ μ_v v·x)² = h²(q·x)²`. So
   `M − h² qqᵀ ⪰ 0`.
3. That matrix has trace `1 − h²`.
4. With `p = 1 − h²` and `Q_E = (M − h² qqᵀ)/p ⪰ 0`, `tr Q_E = 1`, the map `E = Φ_{Q_E}` is
   CPTP and is a mixture of unitaries.
5. Then `(1 − p)·Ad_q + p·E = Φ_M = Σ_v μ_v Ad_v`, a mixture of Clifford unitaries.

So `p_U ≤ (5 − 2√2)/8` for every `U ∈ SU(2)`, hence `θ̃ ≤ (5 − 2√2)/8`.

The script `upper_bound_check.py` checks, on 20000 random `U`:
- the weights are nonnegative and sum to at most 1;
- `h q = Σ` of the weighted vertices;
- `Q_E ⪰ 0` (minimum eigenvalue `0`, up to rounding) and `tr Q_E = 1`;
- the channel identity holds on random inputs.

## Remarks

- The construction also shows `p_U ≤ 1 − 1/N(q)²`, where `N` is the gauge of `K`. At `U₀`,
  `q₀/|q₀|` is a facet normal, so the bound and the lower bound of the Lean file meet there.
- The only non-elementary input is the facet structure of the 288-cell. It is not needed in the
  proof above: the two-cell certificate verifies Step 1 directly.

## Lean plan (estimate, not started)

| Part | Lines |
|---|---|
| `SU(2)` matrices on `Fin 1 → F2` as `Σ q_j τ_j`, with `q` a real unit vector | about 100 |
| `Φ_G`: Kraus form from `G = BᵀB`, trace preservation, `Ad_q = Φ_{qqᵀ}`, linearity in `G` | about 150 |
| V48 as a predicate; invariance under signed permutations; `U_v ∈ Clifford (Fin 1)` (`U_v` permutes `X, Y, Z` up to signs) | about 200 |
| Step 1: sorting reduction (Tuple.sort or explicit case analysis) and the two cells | about 200 |
| Step 2 and the assembly `p* ∈ admissible U`, `thetaTilde ≤ p*`, `thetaTilde = p*` | about 150 |
| **Total** | **about 800** |
