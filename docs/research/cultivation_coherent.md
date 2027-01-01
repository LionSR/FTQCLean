# The cultivation check stage under coherent noise with a bath (plan)

Status, 2026-12-25: proved in Lean in `FTQCLean/FT/Magic/Cultivation/CoherentCheck.lean`
(`CultivationCoherent.Stage.stage_bound`, `CultivationCoherent.proj_mul_mem_corr`).
* "Correct" is stated through the components along code states, the subspace `corr`, without a
  final code-space projector.
* `L` counts the check locations too.

## Literature

The following were read in full: Gidney–Shutty–Jones 2409.17595, 2603.18457, 2610.06828,
2611.04909, 2003.03049, 1410.7808, 2410.07327. None has a theorem bounding the accepted
magic-state error, or the acceptance probability, under coherent or non-Markovian noise.
* Gidney–Shutty–Jones never use the word "coherent". Their model is "10−3 uniform depolarizing
  circuit noise".
* 2603.18457 studies coherent errors in the S-state proxy of cultivation, numerically and to
  leading order.
* 2611.04909 certifies which faults are detected, also for diagonal coherent errors, but bounds
  no fidelity.
* 2610.06828, Theorem 4.1, is for stochastic faults.

## (1) The model, and the bridge from `Cultivation.run`

The library's `FTQCLean/FT/Magic/Cultivation/TransversalCheck.lean` works with a run: a list of `Step`s, which are
projectors onto check outcomes and arbitrary faults. It proves `run_postselect`: if all faults
lie in `checkSpan M S` with `|S| < d`, then after a final `+1` check the code-space part of the
output is a multiple of `P ψ`. It has no bath and no probabilities.

The model with a bath:
* **Space.** Functions `(∀ i, X i) → H`, where `H` is a bath (any complex inner product space).
  A system matrix `A` and a bath operator `B` act as `A ⊠ B`:
  `(A ⊠ B) Ψ (x) = Σ_y A x y • B (Ψ y)`.
* **The check stage.** It has `R` rounds. Each round is a block of *slot locations* followed by
  the check `M`, postselected on `+1`. The check is the projector `proj M ⊠ 1` and is ideal; the
  noise of its circuit is carried by the slots. A final ideal syndrome measurement projects onto
  the code space, `P_Q ⊠ 1`.
* **A slot location `l` on one site `s_l`** performs `V_l = G_l + D_l`.
  * `G_l = 1 ⊠ A_l`: the ideal action is the identity on the system, with any isometry `A_l` on
    the bath (the bath's own dynamics, with memory).
  * `D_l` lies in the span of `{A ⊠ B : A ∈ checkSpan M {s_l}}`. That is any operator on the site
    `s_l` and the bath, or such an operator times `M` (a hook fault of a transversal check).
  * **Deviation `≤ q` per location** means `‖V_l − G_l‖ ≤ q` in operator norm on
    system ⊗ bath, and `‖V_l‖ ≤ 1`.
  * The bath may correlate faults in space and time without restriction.
* **Fault paths.** `W_Φ` is the time-ordered product with `D_l` at the slots of `Φ`, `G_l` at the
  other slots, and the ideal projectors. Then `v = Σ_Φ W_Φ (ψ ⊠ h)` is the accepted unnormalized
  output, for a code state `ψ ∈ Q` and a unit bath vector `h`.
  * The weights are locally bounded with rate `q` at the slots and rate `0` at the projectors.
    The projectors are contractions with deviation `0`, so `MarkovianNoise`/`markovWeight` give
    this.
* **The bridge lemma (bath-extended `run_postselect`).**
  * Expand a fault path with `|Φ| < d` as a finite sum of `A_k ⊠ B_k`. Each `A_k` is a `run` whose
    faults lie in `checkSpan M S` with `S = {s_l : l ∈ Φ}`, so `|S| < d`.
  * By `proj_mul_postselect`, `P_Q A_k ψ = c_k P_Q (proj M ψ)`.
  * Summing, `(P_Q ⊠ 1) W_Φ (ψ ⊠ h) = (P_Q proj M ψ) ⊠ h_Φ`. The accepted code-space part is the
    checked magic state tensored with a bath vector.
  * This is the hypothesis `hG` of `CoherentPostselection.infDist_accepted_le`, for the closed
    subspace `S_ψ = span(P_Q proj M ψ) ⊗ H` and "bad" meaning `|Φ| ≥ d`.

## (2) The bound and its order

Let `L` be the number of slots.
* **Acceptance.** `‖W_∅ (ψ ⊠ h)‖ = 1`, because the ideal path is accepted and the `A_l` are
  isometries. So `p_acc = ‖v‖² ≥ (1 − ((1 + q)^L − 1))²`.
  * The checks are interleaved, so A1's orthogonal-complement form gives only this
    first-order bound.
  * For unitary slot operations without a bath, a second-order bound `1 − O((Lq)²)` is
    plausible but not claimed.
* **Accepted error.** By `infDist_accepted_le` and `norm_sum_card_ge_le`, the normalized accepted
  output is within `C(L, d) (2 e q)^d / (1 − ((1 + q)^L − 1))` of `S_ψ`. The conditions are
  `2q(L − d − 1) ≤ d` and `(1 + q)^L − 1 < 1`.
  * This is an amplitude. The accepted infidelity, the squared distance, is at most
    `[C(L, d) (2eq)^d / (1 − ((1 + q)^L − 1))]²`, of order `q^{2d}` relative to the accepted
    norm, since the bound already divides by `‖v‖`.
  * **When `p_acc` is small**, `(1 + q)^L − 1` near `1`, the bound becomes vacuous. That is
    correct: with a bath, a long postselected stage can be made to accept only failing runs (B2,
    `CoherentNoThreshold`). The bound is a fixed-size statement and needs `L q ≲ ln 2`; for a
    stage of `L ≈ 700` slots that means `q ≲ 10⁻³`.
* **Comparison with Gidney–Shutty–Jones.** Their depolarizing analysis gives postselected error
  of order `p^d`, with `p` the per-location fault probability. Here coherent noise of amplitude
  `q`, twirled to `p ≈ q²`, gives `q^{2d} ≈ p^d`: the same exponent, so coherence and the bath
  cannot change it, with crude constants `C(L, d)² (2e)^{2d}`.

## Not covered

* Misreported check outcomes. The library treats them in `run_append_checks` and
  `fault_distance` in its own model; here the checks are ideal projectors.
* The grafting and escape stages, and the T-gate implementation of the `H_XY` check. The check is
  the abstract transversal involution `M`.
* Slots on more than one site: fault distance is counted in single-site slots.

## Lean plan, about 300–400 lines

1. The space and `⊠`, with norm bounds.
2. Locations and weights. This reuses `markovWeight` and `isLocallyBounded_markovWeight` with the
   ordered product.
3. The bridge lemma, by induction on the slot list, keeping `A ∈ checkSpan` per term (span
   induction as in `proj_mul_postselect`).
4. Assembly with `CoherentPostselection.infDist_accepted_le` and `norm_sum_card_ge_le`, plus the
   acceptance bound.
