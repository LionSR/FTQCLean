/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentDistill
import FTQCLean.FT.Tower.CoherentFeedForwardTower

/-!
# Theorem 15.5 under coherent noise with magic states distilled inside the tower

`FTQCLean.FT.Tower.CoherentFeedForwardTower` proves Gottesman's Theorem 15.5 under coherent
non-Markovian noise with a shared bath for every Clifford circuit with causal feed-forward on an
encoded input (`QFF.statDist_ff_le`), magic states included, but its magic states are an input
supplied *perfect* and noiselessly encoded. This file feeds the consumer `A` by factories of `r`
rounds of 15-to-1 distillation (`DistillTower.comp`) and runs the composite (factories and
consumer, a Clifford circuit with causal feed-forward) in the coherent feed-forward Steane tower:
the factories are protected by the tower like any Clifford circuit, and their raw magic states
may carry coherent, correlated errors of infidelity `p` (`QDistill.LeafStoch`), which the
factories distill away (`QDistill.comp_statDist_le_coh`, `FTQCLean.FT.Tower.CoherentDistill`).
The output is compared with `A` on **perfect** magic states.

## Main statements

* `QDistill.statDist_distill_ff_le`: at the level `L`, for every isometric causal coherent noise
  with feed-forward of amplitude `q₀` below the threshold with outcome-independent ideal bath
  dynamics, every raw input `ψ` with locally stochastic leaf errors of infidelity `p`, and every
  initial state of computer and bath within `η` of `|0⟩ ⊗ Enc_L ψ ⊗ h₀`, the outcome distribution
  is within `2 ε (1 + ε) + η (2 + η) / 2 + 2 √(|R| 105 ^ (2 ^ r - 1) p ^ (2 ^ r))` of the outcome
  distribution of `A` on perfect magic states, `ε = (1 + p_L) ^ T - 1`, `T` the number of
  locations of the composite.
* `QDistill.exists_distill_ff_le` (**any accuracy**): for `q₀ < 1 / 10484640`, `105 p < 1` and
  `δ > 0` there are a number of rounds `r` and a level `L₀` such that at every level `L ≥ L₀` the
  error is at most `δ`, for every such noise and every such raw input.
* `QDistill.exists_tInj_distill_rot` (**concrete instance**): the `T` gate by injection
  (`MTower.tInj`), its magic state distilled from raw states `exp(-i φ Z) |T⟩` with
  `105 sin² φ < 1`, under coherent over-rotations `exp(-i θ Z)` after every physical location with
  `|θ| < 1 / 10484640`, reproduces `((2 + √2) / 4, (2 - √2) / 4)` to any accuracy.

## What remains

* **Injection inside the coherent tower.** The raw magic states (with their coherent errors)
  enter the level `L` encoded `L` times noiselessly, as the inputs of `QFF`; `η` covers an
  initial state of computer and bath near such an encoded state. The non-fault-tolerant
  injection encoders at every level (`MInj.jlevel`, done for Pauli noise in
  `FTQCLean.FT.Tower.MagicInjectTower` and `FTQCLean.FT.Tower.CausalTower`) are not modelled
  under coherent noise. Doing it needs Lemma 15.7 (`QIn.gram_runsI`) for the towers with
  injection prefixes, and a Gram argument tolerating non-malignant bad *input* locations whose
  faults entangle the leaves with the bath; an encoder fault leaves a leaf error that is in general
  entangled with the bath, while the theorems here need the logical input in a product with the
  bath up to `η`. The natural route is the coherent analogue of `MInj.jReduction`, with
  `QDistill.GoodIn` (a subspace, closed under the bath-entangled superpositions) as the good
  part.
* The noise is isometric with outcome-independent ideal bath dynamics, the classical controller
  noiseless, and the code the Steane code, as in `QFF`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Theorem 15.5, Lemma 15.7), Sections 13.2, 13.4 and 13.5 (magic states,
injection, distillation, twirling), Section 15.1.1 (coherent over-rotations).
-/

open Matrix Finset

namespace QDistill

open CSSTower HTower STower QCoh CoherentTower MTower QRead ATower QIn QFF MagicTwirl
  GateTeleportation DistillTower

section Tower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]
variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MInj.MagicIn A Rm) (F : Fac)

/-- **Theorem 15.5 under coherent noise with magic states distilled inside the tower**: the
composite of `r`-round factories and the consumer `A` runs on the level `L` of the coherent
feed-forward Steane tower under isometric causal coherent noise of amplitude `q₀` below the
threshold, with outcome-independent ideal bath dynamics. Its raw magic states carry locally
stochastic coherent errors of infidelity `p` (any unit input `ψ`, `|0⟩` on the qubits of `A` that
are not magic), and the initial state of computer and bath is within `η` of the encoded input.
Then the outcome distribution is within `2 ε (1 + ε) + η (2 + η) / 2 +
2 √(|R| 105 ^ (2 ^ r - 1) p ^ (2 ^ r))` of that of `A` on perfect magic states `|T⟩`. -/
theorem statDist_distill_ff_le (ψ : (A.C.Q ⊕ (Rm × F.Q) → F2) → ℂ) (hn : ∑ τ, ‖ψ τ‖ ^ 2 = 1)
    (hz : ∀ q, (∀ r, M.ι r ≠ q) → ZeroAt ψ (.inl q)) {p : ℝ} (hp : 0 ≤ p)
    (hL : LeafStoch (leafQ A M F) ψ p) (L : ℕ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀)
    (hsmall : (1 + 4 * q₀) ^ 810 ≤ 2) (hth : q₀ ≤ thresholdRate cohS 1)
    (N : FFNoise (ilevel (comp A M F) (vecMulVec ψ (star ψ)) L) H q₀)
    (hN : ∀ κ, (N.N κ).IsIsometric) (hB : ∀ κ, (N.N κ).BathIndep) (h₀ : H) (hn₀ : ‖h₀‖ = 1)
    {η : ℝ} (Ψ₀ : StateSp (Cfg (ilevel (comp A M F) (vecMulVec ψ (star ψ)) L).B.L
      (ilevel (comp A M F) (vecMulVec ψ (star ψ)) L).B.Q) H)
    (hΨ₀ : ‖Ψ₀ - vec 0 (encN (comp A M F) (vecMulVec ψ (star ψ)) L ψ) h₀‖ ≤ η) :
    totalVariationDistance (outDistQ (fun x => (comp A M F).C.readout
        ((ilevel (comp A M F) (vecMulVec ψ (star ψ)) L).dec
          (regRec (ilevel (comp A M F) (vecMulVec ψ (star ψ)) L).B.prog x.1)))
        (N.evolution Ψ₀))
      (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤
      2 * ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card (comp A M F).C.L - 1) *
        (1 + ((1 + NonMarkovianLevel.towerRate cohS 1 q₀ L) ^ Fintype.card (comp A M F).C.L -
          1)) + η * (2 + η) / 2 +
        2 * Real.sqrt (Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * p ^ (2 ^ F.dep))) :=
  (totalVariationDistance_triangle _ _ _).trans (add_le_add
    (statDist_ff_le_of_near (comp A M F) hn L hq₀ hsmall hth N hN hB h₀ hn₀ Ψ₀ hΨ₀)
    (comp_statDist_le_coh A M F ψ hn hz hp hL))

omit [Nontrivial H] [DecidableEq Rm] in
theorem sqrt_distill_le {p : ℝ} (hp0 : 0 ≤ p) {r : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hr : (Fintype.card Rm : ℝ) * (105 * p) ^ (2 ^ r) < (δ / 4) ^ 2) :
    2 * Real.sqrt (Fintype.card Rm * (105 ^ (2 ^ r - 1) * p ^ (2 ^ r))) ≤ δ / 2 := by
  have hle : (Fintype.card Rm : ℝ) * (105 ^ (2 ^ r - 1) * p ^ (2 ^ r)) ≤ (δ / 4) ^ 2 := by
    refine le_trans ?_ hr.le
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [mul_pow (105 : ℝ) p]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
      (by positivity)
  have h := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_sq (by positivity)] at h
  linarith

/-- **Theorem 15.5 under coherent noise for Clifford + `T` circuits, magic states distilled,
any accuracy**: for every coherent amplitude `q₀ < 1 / 10484640`, raw infidelity `p < 1 / 105`
and `δ > 0`, there are a number of rounds `r` and a level `L₀` such that at every level
`L ≥ L₀`, for every raw input with locally stochastic leaf errors of infidelity `p` (encoded) and
every isometric causal coherent noise with feed-forward of amplitude `q₀` with
outcome-independent ideal bath dynamics, the outcome distribution of the composite is within
statistical distance `δ` of that of `A` on perfect magic states. -/
theorem exists_distill_ff_le {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hlt : q₀ < 1 / 10484640) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : 105 * p < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r L₀, ∀ L ≥ L₀, ∀ ψ : (A.C.Q ⊕ (Rm × (Fac.depth r).Q) → F2) → ℂ,
      ∑ τ, ‖ψ τ‖ ^ 2 = 1 → (∀ q, (∀ r', M.ι r' ≠ q) → ZeroAt ψ (.inl q)) →
      LeafStoch (leafQ A M (Fac.depth r)) ψ p →
      ∀ N : FFNoise (ilevel (comp A M (Fac.depth r)) (vecMulVec ψ (star ψ)) L) H q₀,
        (∀ κ, (N.N κ).IsIsometric) → (∀ κ, (N.N κ).BathIndep) → ∀ h₀ : H, ‖h₀‖ = 1 →
        totalVariationDistance (outDistQ (fun x => (comp A M (Fac.depth r)).C.readout
            ((ilevel (comp A M (Fac.depth r)) (vecMulVec ψ (star ψ)) L).dec
              (regRec (ilevel (comp A M (Fac.depth r)) (vecMulVec ψ (star ψ)) L).B.prog x.1)))
            (N.evolution (vec 0 (encN (comp A M (Fac.depth r)) (vecMulVec ψ (star ψ)) L ψ) h₀)))
          (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤ δ := by
  obtain ⟨r, hr⟩ := exists_mul_pow_two_pow_lt (Nat.cast_nonneg (Fintype.card Rm) : (0 : ℝ) ≤ _)
    (by positivity : (0 : ℝ) ≤ 105 * p) hp (by positivity : (0 : ℝ) < (δ / 4) ^ 2)
  obtain ⟨L₀, hL₀⟩ := exists_level_statDist_ff_le (H := H) (comp A M (Fac.depth r)) hq₀ hlt
    (half_pos hδ)
  refine ⟨r, L₀, fun L hL ψ hn hz hLs N hN hB h₀ hn₀ => ?_⟩
  have h1 := hL₀ L hL ψ hn N hN hB h₀ hn₀
  have h2 := comp_statDist_le_coh A M (Fac.depth r) ψ hn hz hp0 hLs
  rw [Fac.dep_depth] at h2
  have h3 := sqrt_distill_le (Rm := Rm) hp0 hδ hr
  refine (totalVariationDistance_triangle _ ((comp A M (Fac.depth r)).adaptLaw (vecMulVec ψ
      (star ψ))) _).trans
    ?_
  linarith

end Tower

/-! ### The `T` gate with its magic state distilled from over-rotated raw states -/

section TInj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H]

/-- **The raw input of the `T` injection with an `r`-round factory**: every leaf of the factory
in the over-rotated raw magic state `exp(-i φ Z) |T⟩` (`QDistill.aRot`), `|0⟩` on every other
qubit. -/
noncomputable def tRaw (r : ℕ) (φ : ℝ) :
    ((MInj.withWaits MTower.tInj tMag).C.Q ⊕ (Unit × (Fac.depth r).Q) → F2) → ℂ :=
  prodIn (leafQ (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r)) fun _ => aRot φ

theorem sum_norm_tRaw (r : ℕ) (φ : ℝ) : ∑ τ, ‖tRaw r φ τ‖ ^ 2 = 1 :=
  sum_norm_prodIn (leafQ_injective _ _ _) fun _ => sum_norm_aRot φ

theorem tInj_law :
    (MInj.withWaits MTower.tInj tMag).adaptLaw (MInj.embed tMagicD.ι sigmaT) =
      fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4 :=
  (MInj.adaptLaw_withWaits MTower.tInj tMag _).trans
    ((congrArg MTower.tInj.adaptLaw embed_tMag).trans MTower.tInj_adaptLaw)

/-- **The `T` gate under coherent noise, its magic state distilled from over-rotated raw
states** (concrete instance): the `T` injection `MTower.tInj` fed by an `r`-round factory whose
`15 ^ r` raw states are `exp(-i φ Z) |T⟩` with `105 sin² φ < 1`, run on the level `L` of the
coherent feed-forward Steane tower with every physical location followed by the over-rotation
`exp(-i θ Z)`, `|θ| < 1 / 10484640`. For every `δ > 0` there are `r` and `L₀` such that at every
level `L ≥ L₀` the outcome distribution is within `δ` of `((2 + √2) / 4, (2 - √2) / 4)`, the
statistics of `T† |+⟩` measured in the `X` basis. -/
theorem exists_tInj_distill_rot {θ : ℝ} (hθ : |θ| < 1 / 10484640) {φ : ℝ}
    (hφ : 105 * Real.sin φ ^ 2 < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r L₀, ∀ L ≥ L₀, ∀ h₀ : H, ‖h₀‖ = 1 →
      totalVariationDistance (outDistQ (fun x => (comp (MInj.withWaits MTower.tInj tMag) tMagicD
          (Fac.depth r)).C.readout
          ((ilevel (comp (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r))
            (vecMulVec (tRaw r φ) (star (tRaw r φ))) L).dec
            (regRec (ilevel (comp (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r))
              (vecMulVec (tRaw r φ) (star (tRaw r φ))) L).B.prog x.1)))
          ((rotFF (ilevel (comp (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r))
              (vecMulVec (tRaw r φ) (star (tRaw r φ))) L)
            (igood_level (DistillTower.isDensity_pure _ (sum_norm_tRaw r φ)) L) H θ).evolution
            (vec 0 (encN (comp (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r))
              (vecMulVec (tRaw r φ) (star (tRaw r φ))) L (tRaw r φ)) h₀)))
        (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤ δ := by
  obtain ⟨r, L₀, h⟩ := exists_distill_ff_le (H := H) (MInj.withWaits MTower.tInj tMag) tMagicD
    (Real.sqrt_nonneg (2 - 2 * Real.cos θ)) ((sqrt_two_sub_two_cos_le θ).trans_lt hθ)
    (sq_nonneg (Real.sin φ)) hφ hδ
  refine ⟨r, L₀, fun L hL h₀ hn₀ => ?_⟩
  have hz : ∀ q, (∀ r', tMagicD.ι r' ≠ q) → ZeroAt (tRaw r φ) (.inl q) := fun q hq =>
    zeroAt_prodIn _ fun y e => gr_ne_inl _ tMagicD (Fac.depth r) hq e
  have hLs : LeafStoch (leafQ (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r))
      (tRaw r φ) (Real.sin φ ^ 2) :=
    leafStoch_prod (leafQ_injective _ _ _) (fun _ => sum_norm_aRot φ)
      fun _ => (infid_aRot φ).le
  have h1 := h L hL (tRaw r φ) (sum_norm_tRaw r φ) hz hLs
    (rotFF _ (igood_level (DistillTower.isDensity_pure _ (sum_norm_tRaw r φ)) L) H θ)
    (fun _ => rotNoise_isIsometric _ θ) (fun _ => rotNoise_bathIndep _ θ) h₀ hn₀
  rwa [tInj_law] at h1

end TInj

end QDistill
