/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.DecoderAverage
import FTQCLean.Stabilizer.Hilbert.Recovery.DecoderScore
import FTQCLean.Quantum.Code.Locality.LogicalCuts

/-!
# A single support certificate within a factor two of any decoder

Given any decoder `D` of a stabilizer encoder, keep the regions
on which every Pauli scores strictly above one half. They admit
a common exact recovery, even on their coherent span.

For every law of the fault set, the excluded probability is at
most twice the entanglement infidelity of `D` against one fixed
assignment of Paulis to the sets. The estimate is simultaneous
over all laws and uses no stochastic hypothesis.
-/

open Finset Matrix Capacity IndependentNoise KrausFamily Pauli QCode

namespace StabCode

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]
    {S : StabCode ι} {D : KrausFamily (ι → F2) B} {V : Encoder S.codeSpace B}
    {w : Finset ι → ℝ}

/-- The supports of Pauli errors whose score is at most one half. -/
noncomputable def lowScore (V : Encoder S.codeSpace B) (D : KrausFamily (ι → F2) B) :
    BadFamily ι :=
  (univ.filter fun P : Pauli ι => D.score (toMatrix P * V.toMatrix) ≤ 1 / 2).image
    GenPauli.support

theorem not_avoiding_lowScore {T : Finset ι} :
    ¬ (lowScore V D).Avoiding T ↔
      ∃ P : Pauli ι, P.support ⊆ T ∧ D.score (toMatrix P * V.toMatrix) ≤ 1 / 2 := by
  rw [BadFamily.not_avoiding_iff]
  constructor
  · rintro ⟨_, hm, ht⟩
    obtain ⟨P, hp, rfl⟩ := mem_image.mp hm
    exact ⟨P, ht, (mem_filter.mp hp).2⟩
  · rintro ⟨P, hp, hs⟩
    exact ⟨_, mem_image.mpr ⟨P, mem_filter.mpr ⟨mem_univ _, hs⟩, rfl⟩, hp⟩

theorem corrects_lowScore [Nonempty B] (V : Encoder S.codeSpace B) (hd : D.IsTP) :
    S.codeSpace.Corrects
      (regionErrors (fun _ : ι => F2) {T | (lowScore V D).Avoiding T}) := by
  apply (corrects_score_gt_half V hd).of_subset_span
  rintro E ⟨T, ht, he⟩
  have hm : E ∈ Subalgebra.toSubmodule
      (supportedOperators (fun _ : ι => F2) T).toSubalgebra := he
  rw [← GenPauli.span_toMatrix_support_subset phaseChar isPrimitive_phaseChar_toPhase T] at hm
  refine Submodule.span_mono ?_ hm
  rintro _ ⟨P, hp, rfl⟩
  exact ⟨P, lt_of_not_ge fun hl => not_avoiding_lowScore.mpr ⟨P, hp, hl⟩ ht, rfl⟩

/-- The witness chooses just one Pauli per set, once and for all
distributions. The decoder being tested need not be a Pauli decoder. -/
theorem exists_lowScore_witness (V : Encoder S.codeSpace B) (hd : D.IsTP) :
    ∃ U : Finset ι → Pauli ι, (∀ T, (U T).support ⊆ T) ∧
      ∀ w : Finset ι → ℝ, (∀ T, 0 ≤ w T) → ∑ T, w T = 1 →
        ∑ T with ¬ (lowScore V D).Avoiding T, w T ≤
          2 * (1 - entFidelity
            (D.comp (mixture w fun T => toMatrix (U T) * V.toMatrix)).map) := by
  have he (T : Finset ι) : ∃ P : Pauli ι, P.support ⊆ T ∧
      (¬ (lowScore V D).Avoiding T → D.score (toMatrix P * V.toMatrix) ≤ 1 / 2) := by
    by_cases ht : (lowScore V D).Avoiding T
    · exact ⟨1, by simp [GenPauli.support_def], fun h => (h ht).elim⟩
    obtain ⟨P, hp, hs⟩ := not_avoiding_lowScore.mp ht
    exact ⟨P, hp, fun _ => hs⟩
  choose U hu hs using he
  refine ⟨U, hu, fun w hw ht => ?_⟩
  rw [entFidelity_comp_mixture hw, ← ht, ← sum_sub_distrib, Finset.mul_sum, sum_filter]
  refine sum_le_sum fun T _ => ?_
  by_cases hm : (lowScore V D).Avoiding T
  · rw [ite_eq_right (not_not.mpr hm)]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr
      (mul_le_of_le_one_right (hw T) (hd.score_le_one (error_isometry V _))))
  · rw [ite_eq_left hm]
    have h := mul_le_mul_of_nonneg_left (hs T hm) (hw T)
    linarith

/-- **Distribution-free rounding.** Replace any quantum decoder
by a common exact recovery on a downward closed family of supports.
Even its worst diamond distance against arbitrary branch channels
is bounded by twice the original decoder's entanglement infidelity
on a single Pauli assignment. Both choices are independent of the
fault law. -/
theorem support_recovery_factor_two [Nonempty B] (V : Encoder S.codeSpace B) (hd : D.IsTP) :
    ∃ (R : KrausFamily (ι → F2) B) (U : Finset ι → Pauli ι),
      IsQECCWith V.toMatrix R
        (regionErrors (fun _ : ι => F2) {T | (lowScore V D).Avoiding T}) ∧
      (∀ T, (U T).support ⊆ T) ∧
      ∀ w : Finset ι → ℝ, (∀ T, 0 ≤ w T) → ∑ T, w T = 1 →
      ∀ K : Finset ι → KrausFamily (ι → F2) (ι → F2), (∀ T, (K T).IsTP) →
      (∀ T j, ((K T).op j).IsSupportedOn T) →
      diamondNorm (LinearMap.id -
        (R.comp (weightedSum w fun T =>
          (K T).comp (KrausFamily.single V.toMatrix))).map) / 2 ≤
        2 * (1 - entFidelity
          (D.comp (mixture w fun T => toMatrix (U T) * V.toMatrix)).map) := by
  obtain ⟨R, hr⟩ := V.isQECC_iff.mpr (corrects_lowScore V hd)
  obtain ⟨U, hu, hf⟩ := exists_lowScore_witness V hd
  refine ⟨R, U, hr, hu, fun w hw ht K hk hs => le_trans ?_ (hf w hw ht)⟩
  exact hr.half_diamondNorm_le V.isometry _ hw ht hk fun T hT j =>
    Submodule.subset_span ⟨T, hT, hs T j⟩

end StabCode
