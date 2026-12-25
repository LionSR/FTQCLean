# Random-frame `k`-body `Z` noise: the analogue of `PairPhases.sum_errorProb_superset_le` (paper)

Question (coordinator): Statement 32 and `PairPhases.sum_errorProb_superset_le` treat
`H = ∑ J_{ab} Z_a Z_b` between fresh random `X` frames. Here the question is
`H = ∑_{|T|=k} J_T Z_T`, with `Z_T = ∏_{a∈T} Z_a` and terms of several sizes allowed.
* Does `P(E ⊇ S) ≤ (C R)^{#S}` hold with **square-summable** strengths, and with which
  `k`-dependence?
* How does it compare with the weighted criterion of `KBodyThreshold`?

Nothing here is in Lean.

## 1. What carries over unchanged

* **Exact channel.** The twirl argument of Statement 32, step 1, uses only that `H` is diagonal in
  the `Z` basis. So for every Z-type `k`-body `H` the frame average is a Pauli `Z` channel:
  `P(E) = |c_E|²`, with `c_E = 2^{-n} ∑_z e^{-iH(z)} z_E`.
* **Top part.** `P(E ⊇ S) = E_z |Δ_S e^{-iH}|²` (`sum_superset_le_topPart`).

## 2. The top-part expansion for `k`-body terms

* Split every term by its trace on `S`: for `∅ ≠ A ⊆ S`, put
  `h_A(z_out) = ∑_{T : T ∩ S = A} J_T z_{T∖S}`.
* `h_A` is a polynomial of degree `≤ k − #A` in the signs outside `S`, a Rademacher chaos. For
  `T ⊆ S` it is the constant `J_T`.
* Then `H = ∑_A h_A z_A + H_out`, and `e^{-i h_A z_A} = cos h_A − i z_A sin h_A`.
* Expanding gives
  `|Δ_S e^{-iH}| ≤ ∑_{𝓕} ∏_{A∈𝓕} |sin h_A|`,
  over the families `𝓕` of nonempty subsets of `S` whose symmetric difference is `S`.
* For pairs this is Statement 32, step 2: `A = {a}` gives the field `h_a`, and `A = {a,b}` gives
  `J_{ab}`.

## 3. Absolute summability: a clean `k`-body bound (paper proof)

**Claim.** Fix `0 < ε ≤ 1`. Suppose that for every `a ∈ S`
`W_a := ∑_{T ∋ a} |J_T| ε^{−#(T∩S)} ≤ 1`. Then

  `P(E ⊇ S) ≤ (e ε)^{2 #S}`.

*Proof.*
1. `|sin h_A| ≤ κ_A := ∑_{T∩S=A} |J_T|`.
2. A family whose symmetric difference is `S` covers `S`, so `∑_{A∈𝓕} #A ≥ #S`. Hence
   `∏_{A∈𝓕} κ_A ≤ ε^{#S} ∏_{A∈𝓕} κ_A ε^{−#A}`.
3. Summing over all families,
   `∑_𝓕 ∏_{A∈𝓕} κ_A ε^{−#A} ≤ ∏_A (1 + κ_A ε^{−#A}) ≤ exp ∑_{a∈S} ∑_{A∋a} κ_A ε^{−#A} ≤ e^{#S}`.
4. Square it. ∎

**Comparison with `KBodyThreshold`** (Hamiltonian noise without frames, operator norms).
* The weighted criterion there is `∑_{events ∋ l} ‖X−1‖ ε^{−#supp} ≤ 1` and gives the amplitude
  rate `ε`.
* With random frames the same weighted condition gives the **probability** rate `(e ε)²`, so the
  rate is squared. For pairs this is why Statement 32 has `R ~ λ` where AKP has `√λ`.
* The weight is `ε^{−#(T∩S)}`, not `ε^{−#T}`. Only the part of a term inside `S` is charged.
* The `k`-dependence is the same as in `kbody_rate_two_m_alpha` / `kbody_rate_four_m_alpha`. It suffices that
  `∑_{T∋a, #T=k} |J_T| ≤ f_k α^k` with `∑_k f_k (α/ε)^k ≤ 1`. In particular `f_k ≤ k!` is not
  needed: the `(k−1)!` of Preskill's ordered sums does not enter, because here `J_T` is indexed
  by sets.

## 4. Square summability: what works and what does not

**Linear fields (`#(T∖S) = 1`).**
* The fields `h_A = ∑_b J_{A∪b} z_b` are linear forms. Statement 32's argument applies verbatim:
  * replace the signs by Gaussians, since Rademacher moments are ≤ Gaussian moments for
    nonnegative coefficients;
  * apply Wick's formula, then haf² ≤ perm ≤ ∏ row sums.
* Result: `E ∏_{A∈𝓕} h_A² ≤ ρ^{#𝓕}` with
  `ρ = 2 max_A ∑_{A'} ∑_b |J_{A∪b}| |J_{A'∪b}|`.
* This is the `k`-body version of `ρ_S`, and it needs only square summability in the outside
  index `b`. So the absolute row sum `∑_b |J_{A∪b}|` is replaced by its square-summable
  counterpart, exactly as for pairs.

**Higher chaos (`#(T∖S) ≥ 2`).**
* `h_A` is a chaos of degree `d = #(T∖S) ≥ 2`. The Gaussian domination still holds: for
  polynomials with nonnegative coefficients, `E ∏ z^{m} ∈ {0,1} ≤ E ∏ g^{m}`.
* But Wick's formula now sums over pairings of `2 #𝓕 · d` variable slots. "Even covers" by
  hyperedges are not pairings: three outside pairs `{x,y}, {y,z}, {x,z}` have even total
  multiplicity without being matched in pairs.
* The natural bound is `E ∏_{A∈𝓕} h_A² ≤ (C_d ρ_d)^{#𝓕}`, with
  `ρ_d = max_A ∑_{A'} ∑_{T,T' : (T∖S)∩(T'∖S) ≠ ∅} |J_T||J_{T'}|`, the overlap covariance.
* `C_d` would grow with `d`. Diagram counting suggests `C_d ≤ (2d−1)!!` or `d^d`. I have no proof.
  * The haf ≤ √perm trick does not extend directly to hypergraph Wick sums.
  * A hypercontractive Hölder bound gives `‖h‖_{2n} ≤ (2n−1)^{d/2} ‖h‖_2`. That grows with `n = #𝓕`,
    so it is useless here.
* Physical relevance: for power-law `k`-body terms the dangerous part for sparse `S` is
  `#(T∩S) = 1` with `k−1` outside sites, which has degree `k − 1`. So for `k ≥ 3` the square-summable
  improvement **needs** the higher-chaos bound. The linear case covers only `k = 2`, and the
  `#(T∖S) = 1` parts of larger terms.

## 5. Summary

| Statement | Status | k-dependence |
|---|---|---|
| Exact Pauli channel, top-part formula | carries over (any diagonal `H`) | none |
| Absolute summability: `P(E⊇S) ≤ (eε)^{2#S}` if `∑_{T∋a} |J_T| ε^{−#(T∩S)} ≤ 1` | paper proof above | the weighted condition of `KBodyThreshold`, with `#(T∩S)` in place of `#T` |
| Square summability, linear fields (`#(T∖S) = 1`) | Statement 32's proof applies | none |
| Square summability, chaos of degree `d ≥ 2` | open; conjectured constant `C_d` (e.g. `(2d−1)!!`) | through `C_{k−1}` |

**Recommendation.** If Lean is wanted:
* The absolute-summability bound (§3) is short. It reuses `PairPhases`' Fourier set-up and needs no
  moment bounds; I estimate under 300 lines.
* The square-summable `k ≥ 3` version needs the higher-chaos moment lemma first. That is a genuine
  open combinatorial step: a hypergraph analogue of haf² ≤ perm.

## 6. The hypergraph moment lemma: tests and status (scripts: `kbody_random_frames/`)

**Statement tested.** Let the fields be `h_i = ∑_B c_{i,B} z_B`, `i = 1..n`, with `c ≥ 0` and
`#B ≤ d`. Put `O_{ij} = ∑_{B ∩ B' ≠ ∅} c_{i,B} c_{j,B'}` and `ρ = max_i ∑_j O_{ij}`. Claim:
`E ∏_i h_i² ≤ (C_d ρ)^n`.

Reduction: by Parseval on the Rademacher basis, `E ∏ h_i² = ∑_U a_U²`, where `a_U` is the
coefficient of `z_U` in `∏ h_i`. So the left side is a weighted count of even covers by the
`2n` chosen sets `B_1, …, B_n, B'_1, …, B'_n`. For `d = 1` these are pairings, and Statement 32's
`haf² ≤ perm` applies.

**Exact numerics** (exact averages over all sign vectors, up to 12 outside sites):
* **Random families,** `d ∈ {2,3}`, `n ≤ 6`: `max E^{1/n}/ρ = 1.000`, attained at `n = 1`, where
  `E h² = ∑ c² ≤ ρ`.
* **Dense identical chaoses** (all `d`-sets on `m` sites, `n` copies): `E^{1/n}/ρ` stays `≤ 0.18`
  for `d = 2` and `≤ 0.11` for `d = 3` (`m ≤ 12`, `n ≤ 6`). It saturates in `n`.
* **Adversarial hill-climbing** over the sets and coefficients (`d = 2,3`, `n = 3..5`, `m = 8,9`):
  the best is `0.70`. There is no growth with `n`.

**Scaling check: why the dense chaos is not a counterexample.**
* For a dense degree-`d` chaos on `m` sites, `‖h‖_{2n} ~ n^{d/2} σ` for `n ≲ m`, so
  `E h^{2n} ~ n^{dn} σ^{2n}`.
* But `ρ ~ n·m^{d-1}·σ²`, because the overlap sum counts `~ m^{d-1}` partners per set.
* The required `n^{d-1} ≤ C m^{d-1}` holds throughout the Gaussian regime `n ≲ m`.
* The hypercontractive growth is therefore absorbed by the overlap normalization.

**Status.**
* No counterexample. The evidence is consistent even with `C_d = 1` in the tested range.
* Not proved for `d ≥ 2`.
* The spanning-tree peeling of Wick diagrams gives a bound only with mixed norms: site strengths
  `max_x ∑_{B∋x} c_B`, an absolute-type quantity, at branching factors. So the pure `ρ_d` form
  needs a genuinely new argument, a hypergraph analogue of `haf² ≤ perm`.

### 6.1 The case `d = 2`: partial proof (paper)

**Setting.** Take homogeneous quadratic fields `h_i = ∑_{x<y} c_i(x,y) z_x z_y` with `c ≥ 0`. Let
`M_i` be the symmetric coefficient matrix, with zero diagonal. Linear parts are handled as in
`d = 1`.

1. **Gaussian comparison.** `E ∏ h_i² ≤ E ∏ (g^T M_i g / 2)²` for standard Gaussians `g`. This
   holds because Rademacher monomial moments are `≤` Gaussian ones and all coefficients are
   `≥ 0`.
2. **Cumulant expansion.** The joint cumulants of Gaussian quadratic forms are
   `κ(Q_1, …, Q_k) = 2^{k−1} ∑_{cyclic orders} tr(M_{i_1} ⋯ M_{i_k})`. Hence, writing the `n`
   squares as `2n` factors (each `i` twice),
   `E ∏_{j=1}^{2n} Q_j ≤ 2^{2n} ∑_{σ} ∏_{cycles (j_1…j_k) of σ} tr(M_{j_1} ⋯ M_{j_k})`,
   where `σ` runs over the permutations of the `2n` factors without fixed points. A fixed point
   would be `tr M = 0`.
3. **Even cycles.** `tr(M_1 ⋯ M_k) ≤ ∏_t O_{t,t+1}^{1/2}`. Proof:
   * Hölder gives `tr ≤ ∏ ‖M_{2t−1} M_{2t}‖_{S_{k/2}}` for one pairing and the same for the shifted
     pairing.
   * Take the geometric mean of the two bounds.
   * For nonnegative matrices, `‖A‖_{S_p} ≤ ‖A‖_{S_1} ≤ ∑_{xy} A_{xy}`.
   * The entry sum of `M_s M_t` is `≤ O_{st}`.

   Odd cycles need an extra Cauchy–Schwarz step; I have not checked a clean form.
4. **Consequence, if odd cycles obey the same bound.** `E ∏ h_i² ≤ 2^{2n} perm(√O)_{2n×2n}`, where
   `√O` is taken entrywise. That gives `E ∏ h_i² ≤ (4 ρ̂)^{2n}` with
   `ρ̂ = max_i ∑_j O_{ij}^{1/2}`.

**Gap.** `ρ̂² ≥ ρ`. The square root of the overlap appears **inside** the row sum, because the
cycle-cover sum is already permanent-like. For `d = 1` the object is a hafnian, and
`haf² ≤ perm` supplies the square root outside.
* So steps 1–4 give the moment lemma with `ρ̂²`, a slightly stronger summability condition:
  `∑_j √O_{ij}` bounded instead of `∑_j O_{ij}`. With a constant `C_2 = 16`, not growing with `n`.
* The pure `ρ_2` form still needs a hafnian-type square root at the level of cycle covers. Open.
* Physically, for power-law couplings `√O_{ij}` decays like the square root of the overlap. The
  `ρ̂` condition is then intermediate between absolute and square summability.

**Odd cycles (status).**
* **Numerics:** for 3-cycles the conjectured bound `tr(M_1 M_2 M_3) ≤ (O_{12} O_{23} O_{31})^{1/2}`
  holds in 3000 random trials (`kbody_random_frames/odd.py`, `m ≤ 7`). Equality holds on a single
  triangle.
* **Proof attempts.** Writing `P_{st}` for the 2-path weights, so that `∑ P_{st} ≤ O_{st}`, the
  trace is `∑_{xyz} (P_{12} P_{23} P_{31})^{1/2}`.
  * Plain Hölder or Cauchy–Schwarz gives only mixed bounds, such as `O_{12} σ_3` or
    `‖M_1‖_F ‖M_2‖_F ‖M_3‖_F`, the Loomis–Whitney type.
  * A clean proof of the geometric-mean form is not found.
* **Odd `k ≥ 5`:** not tested.
* **Conclusion:** §6.1's conditional bound `E ∏ h_i² ≤ (4ρ̂)^{2n}` stays conditional on the odd-cycle
  inequality.
