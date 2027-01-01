/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Capacity.DiamondDecoder
import FTQCLean.FT.Noise.Models.FaultWeightMarginal
import FTQCLean.Quantum.Channel.Capacity.BlockPatterns
import FTQCLean.Stabilizer.LDPC.UnflaggedRecovery

/-!
# Unflagged quantum noise on interleaved rows

Good supports are defined on rows, independently of the width of
each row and of the channel acting there. A single decoder extracts
an identity component of weight at least the probability of the good
supports. No row flags are passed to this decoder.
-/

open Finset Matrix Capacity KrausFamily SmallSetFlip

namespace StabCode

variable {ι κ k m : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype k] [DecidableEq k] [Nonempty k] [Fintype m] [DecidableEq m] [Nonempty m]
  {S : StabCode ι} {F : BadFamily ι}

/-- Any locally stochastic classical mixture of quantum channels,
including channels coupling multiple affected rows. -/
theorem CorrectsAvoiding.robust_decoder (h : S.CorrectsAvoiding F)
    (U : Encoder (S.copies κ).codeSpace k) :
    ∃ D : KrausFamily (ι × κ → F2) k, D.IsTP ∧
      ∀ {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {E : Ω → Finset ι} {p : ℝ}
        (K : Ω → KrausFamily (ι × κ → F2) (ι × κ → F2)),
        (∀ a, 0 ≤ μ a) → (∑ a, μ a) = 1 → IsLocalStochasticSet μ E p → (∀ a, (K a).IsTP) →
        (∀ a i, IsSupportedOn (X := fun _ : ι × κ => F2) ((K a).op i) (E a ×ˢ univ)) →
        ∃ r : ℝ, 1 - r ≤ F.enumerator (fun _ => p) ∧
          IdentityBranch (D.map ∘ₗ (∑ a, (μ a : ℂ) • (K a).map) ∘ₗ
            (KrausFamily.single U.toMatrix).map) r := by
  obtain ⟨D, hd, hg⟩ := h.exists_decoder U
  refine ⟨D, hd, ?_⟩
  intro Ω _ μ E p K hp hw he hk hm
  let P (a : Ω) := D.map ∘ₗ (K a).map ∘ₗ (KrausFamily.single U.toMatrix).map
  let r (a : Ω) : ℝ := if F.Avoiding (E a) then 1 else 0
  have hh (a : Ω) : IdentityBranch (P a) (r a) := by
    unfold P r
    split
    next ha =>
      rw [hg _ (hk a) fun i => Submodule.subset_span ⟨E a, ha, hm a i⟩]
      let N : KrausFamily k k := ⟨Empty, Empty.elim⟩
      refine ⟨N, ?_⟩
      have hn : N.map = 0 := by
        refine LinearMap.ext fun ρ => ?_
        simp [N, KrausFamily.map_apply]
      simp [hn]
    refine ⟨D.comp ((K a).comp (KrausFamily.single U.toMatrix)), ?_⟩
    simp only [Complex.ofReal_zero, zero_smul, zero_add]
    refine LinearMap.ext fun ρ => ?_
    rw [map_comp, map_comp]
    rfl
  refine ⟨∑ a, μ a * r a, ?_, ?_⟩
  · have ht := sum_filter_add_sum_filter_not univ (fun a => F.Avoiding (E a)) μ
    rw [hw] at ht
    have hr : (∑ a, μ a * r a) = ∑ a with F.Avoiding (E a), μ a := by
      simp only [r, mul_ite, mul_one, mul_zero, sum_filter]
    rw [hr, sub_eq_of_eq_add' ht.symm, sum_filter_eq_sum_fiber μ E (fun A => ¬ F.Avoiding A)]
    exact BadFamily.prob_not_avoiding_le (he.isLocalStochastic hp hw) F
  have hx := IdentityBranch.mix hp hh
  convert hx using 1
  refine LinearMap.ext fun ρ => ?_
  simp only [P, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]

/-- Independent rows with an identity component. The logical decoder
can be fixed before the row channels, their error probabilities and
the labelling of each row's basis are specified. -/
theorem CorrectsAvoiding.amplify (h : S.CorrectsAvoiding F)
    (U : Encoder (S.copies κ).codeSpace k) :
    ∃ D : KrausFamily (ι × κ → F2) k, D.IsTP ∧
      ∀ (e : (κ → F2) ≃ m) {K : KrausFamily m m} {p : ℝ}, K.IsTP → 0 ≤ p → p ≤ 1 →
        IdentityBranch K.map (1 - p) →
        ∃ r : ℝ, 1 - r ≤ F.enumerator (fun _ => p) ∧
          IdentityBranch (D.map ∘ₗ
            ((KrausFamily.pi fun _ : ι => K).reindex (groupRows ι e) (groupRows ι e)).map ∘ₗ
            (KrausFamily.single U.toMatrix).map) r := by
  obtain ⟨D, hd, hg⟩ := h.robust_decoder U
  refine ⟨D, hd, fun e K p hk hp hp' hK => ?_⟩
  obtain ⟨L, hl, he⟩ := hK.patterns hk hp hp'
  rw [he ι κ e]
  refine hg (E := id) _ (erasureWeight_nonneg hp hp') (sum_erasureWeight p) ?_
    (fun E => (pattern_isTP hl E).reindex _ _) ?_
  · have hμ : (erasureWeight p : Finset ι → ℝ) = faultWeight (fun _ => p) := by
      funext E
      rw [faultWeight_eq_prod, erasureWeight]
    rw [hμ]
    exact (isLocalStochastic_faultWeight (fun _ => hp) (fun _ => hp')).isLocalStochasticSet
  intro E i
  exact supported_groupRows (pattern_support L E i) e

end StabCode
