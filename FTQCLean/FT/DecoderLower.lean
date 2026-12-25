/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MinWeightConverse

/-!
# A lower bound for every decoder

Two fault paths `e` and `c` whose sum is a nontrivial logical have the same syndrome but flip the
observables differently. A decoder sees only the syndrome, so it decodes at most one of them
correctly. Whenever the clean detectors and observables are deterministic, the decoded output law
of every decoder is therefore, away from the ideal law, at least `min(w e, w c)` for every such
pair, summed over disjoint pairs.

## Main results

* `MinWeightConverse.decodeDetObs_ne_or_ne`: every decoder gets one of the two wrong.
* `MinWeightConverse.le_tvDist_mixedLaw_delta_pairs`: a mixture of point masses with one wrong
  point in each pair is far from the right point mass.
* `MinWeightConverse.le_tvDist_mixedDecodedOutLaw_pairs`: **the lower bound for every decoder**.
* `MinWeightConverse.le_tvDist_mixedDecodedOutLaw_splits`: the case of the splits of one logical
  operator into two parts.
-/

open Finset Matrix

namespace MinWeightConverse

open ComposableFT

variable {ι : Type*} [Fintype ι]

/-- **Every decoder gets one of two logically inequivalent fault paths wrong.** If `e + c` is a
nontrivial logical, the decoded outcomes of `e` and of `c` are not both `o₀`. -/
theorem decodeDetObs_ne_or_ne {D O : Type*} [Fintype D] [Fintype O] [DecidableEq D]
    (P : DistProblem D O ι) (dec : Decoder P) (d₀ : D → F2) (o₀ : O → F2) {e c : ι → F2}
    (hlog : P.IsLogical (e + c)) :
    decodeDetObs P dec d₀ (d₀ + P.H *ᵥ e, o₀ + P.L *ᵥ e) ≠ some o₀ ∨
      decodeDetObs P dec d₀ (d₀ + P.H *ᵥ c, o₀ + P.L *ᵥ c) ≠ some o₀ := by
  have hHc : P.H *ᵥ c = P.H *ᵥ e := by
    have h0 := hlog.1
    rw [mulVec_add] at h0
    exact add_eq_zero_vec h0
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  rw [hHc] at h2
  unfold decodeDetObs at h1 h2
  simp only at h1 h2
  split_ifs at h1 h2 with hcons
  have e1 := Option.some.inj h1
  have e2 := Option.some.inj h2
  apply hlog.2
  rw [mulVec_add]
  have key : ∀ a b u v : F2, a + b + v = a → a + u + v = a → b + u = 0 := by decide
  exact funext fun i => key _ _ _ _ (congrFun e1 i) (congrFun e2 i)

/-- **A mixture of point masses with one wrong point in each pair** is, away from the right point
mass, at least `∑_{E ∈ B} min (w E) (w (π E))`, if the partners `π E` of the `E ∈ B` are
distinct, lie outside `B`, and one of `E`, `π E` has a wrong point. -/
theorem le_tvDist_mixedLaw_delta_pairs {Ω Out : Type*} [Fintype Ω] [Fintype Out]
    [DecidableEq Out] {w : Finset Ω → ℝ} (hw0 : ∀ E, 0 ≤ w E) (hw1 : ∑ E, w E = 1)
    (y : Finset Ω → Option Out) (x₀ : Option Out) (B : Finset (Finset Ω))
    (π : Finset Ω → Finset Ω) (hπ : Set.InjOn π B) (hπB : ∀ E ∈ B, π E ∉ B)
    (hB : ∀ E ∈ B, y E ≠ x₀ ∨ y (π E) ≠ x₀) :
    ∑ E ∈ B, min (w E) (w (π E)) ≤ tvDist (mixedLaw w fun E => delta (y E)) (delta x₀) := by
  classical
  set bad : Finset (Finset Ω) := univ.filter fun E => y E ≠ x₀
  refine le_trans ?_ (le_tvDist_mixedLaw_delta hw0 hw1 y x₀ bad fun E hE =>
    (mem_filter.1 hE).2)
  have hdisj : Disjoint B (B.image π) := by
    rw [Finset.disjoint_left]
    intro E hE hE'
    obtain ⟨F, hF, rfl⟩ := mem_image.1 hE'
    exact hπB F hF hE
  have hterm : ∀ E ∈ B, min (w E) (w (π E)) ≤
      (if y E ≠ x₀ then w E else 0) + (if y (π E) ≠ x₀ then w (π E) else 0) := by
    intro E hE
    rcases hB E hE with h | h
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
      have := hw0 (π E)
      split_ifs <;> linarith [min_le_left (w E) (w (π E))]
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
      have := hw0 E
      split_ifs <;> linarith [min_le_right (w E) (w (π E))]
  calc ∑ E ∈ B, min (w E) (w (π E))
      ≤ ∑ E ∈ B, ((if y E ≠ x₀ then w E else 0) + (if y (π E) ≠ x₀ then w (π E) else 0)) :=
        sum_le_sum hterm
    _ = ∑ E ∈ B ∪ B.image π, (if y E ≠ x₀ then w E else 0) := by
        rw [sum_add_distrib, sum_union hdisj, sum_image fun a ha b hb h => hπ ha hb h]
    _ ≤ ∑ E, (if y E ≠ x₀ then w E else 0) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun E _ _ => by
          split_ifs
          · exact hw0 E
          · exact le_rfl
    _ = ∑ E ∈ bad, w E := by rw [sum_filter]

open FTQCLean.Semantics

/-- **The lower bound for every decoder.** If the clean circuit has the deterministic outcome
`(d₀, o₀)` on `ρ`, then for every decoder, every distribution `w` of fault paths and every family
`B` of fault paths with distinct partners `π E ∉ B` such that `E + π E` is a nontrivial logical,
the decoded output law is at least `∑_{E ∈ B} min (w E) (w (π E))` away from the ideal law. -/
theorem le_tvDist_mixedDecodedOutLaw_pairs {Q D O : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c) (dec : Decoder (dem c δ Λ))
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0)
    {w : Finset Λ.Mech → ℝ} (hw0 : ∀ E, 0 ≤ w E) (hw1 : ∑ E, w E = 1)
    (B : Finset (Finset Λ.Mech)) (π : Finset Λ.Mech → Finset Λ.Mech) (hπ : Set.InjOn π B)
    (hπB : ∀ E ∈ B, π E ∉ B)
    (hB : ∀ E ∈ B, (dem c δ Λ).IsLogical (F2.indicator E + F2.indicator (π E))) :
    ∑ E ∈ B, min (w E) (w (π E)) ≤
      tvDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ w) (liftIdeal (delta o₀)) := by
  rw [liftIdeal_delta]
  have hfun : (fun E : Finset Λ.Mech => decodedOutLaw c δ Λ dec d₀ ρ (F2.indicator E)) =
      fun E => delta (decodeDetObs (dem c δ Λ) dec d₀
        (d₀ + (dem c δ Λ).H *ᵥ F2.indicator E, o₀ + (dem c δ Λ).L *ᵥ F2.indicator E)) :=
    funext fun E => decodedOutLaw_eq_delta_of_det c δ Λ dec ρ d₀ o₀ hdet _
  unfold mixedDecodedOutLaw
  rw [hfun]
  exact le_tvDist_mixedLaw_delta_pairs hw0 hw1 _ _ B π hπ hπB fun E hE =>
    decodeDetObs_ne_or_ne _ dec d₀ o₀ (hB E hE)

/-- **The lower bound from the splits of a logical operator.** If the faults at the distinct
mechanisms `f x`, `x ∈ X`, are together a nontrivial logical and `|X| < 2k`, every decoder confuses
the faults on a `k`-subset `Y` of `X` with those on `X \ Y`. -/
theorem le_tvDist_mixedDecodedOutLaw_splits {Q D O V : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O] [DecidableEq V]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c) (dec : Decoder (dem c δ Λ))
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0)
    {w : Finset Λ.Mech → ℝ} (hw0 : ∀ E, 0 ≤ w E) (hw1 : ∑ E, w E = 1) {f : V → Λ.Mech}
    (hf : Function.Injective f) {X : Finset V} {k : ℕ} (hk : X.card < 2 * k)
    (hX : (dem c δ Λ).IsLogical (F2.indicator (X.image f))) :
    ∑ Y ∈ X.powersetCard k, min (w (Y.image f)) (w ((X \ Y).image f)) ≤
      tvDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ w) (liftIdeal (delta o₀)) := by
  have hsub : ∀ Y ∈ X.powersetCard k, Y.image f ⊆ X.image f ∧ (Y.image f).card = k :=
    fun Y hY => ⟨image_subset_image (mem_powersetCard.1 hY).1,
      (card_image_of_injective _ hf).trans (mem_powersetCard.1 hY).2⟩
  have hlow := le_tvDist_mixedDecodedOutLaw_pairs c δ Λ dec ρ d₀ o₀ hdet hw0 hw1
    ((X.powersetCard k).image (·.image f)) (fun F => X.image f \ F) ?_ ?_ ?_
  · rw [sum_image (image_injective hf).injOn] at hlow
    refine (sum_congr rfl fun Y hY => ?_).trans_le hlow
    rw [image_sdiff_of_injOn hf.injOn (mem_powersetCard.1 hY).1]
  · simp only [Set.InjOn, coe_image, Set.mem_image, mem_coe]
    rintro _ ⟨Y₁, h₁, rfl⟩ _ ⟨Y₂, h₂, rfl⟩ h
    have e := congrArg (X.image f \ ·) h
    simpa only [Finset.sdiff_sdiff_eq_self (hsub _ h₁).1,
      Finset.sdiff_sdiff_eq_self (hsub _ h₂).1] using e
  · simp only [mem_image, forall_exists_index, and_imp]
    rintro _ Y hY rfl ⟨Y', hY', h⟩
    have h1 := (hsub Y' hY').2
    rw [h, card_sdiff_of_subset (hsub Y hY).1, (hsub Y hY).2, card_image_of_injective _ hf] at h1
    omega
  · simp only [mem_image, forall_exists_index, and_imp]
    rintro _ Y hY rfl
    rwa [F2.indicator_add_indicator disjoint_sdiff, union_sdiff_of_subset (hsub Y hY).1]

end MinWeightConverse
