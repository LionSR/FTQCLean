/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Capacity.OptimalDecoder
import FTQCLean.Stabilizer.LDPC.Interleave
import FTQCLean.Stabilizer.LDPC.Padding

/-!
# Erasure failure through a sparse inner and outer construction

The probability of a noncorrectable erasure is within a factor two of
optimal infidelity for any stabilizer isometry. A single event per inner
block controls every encoded column. Both the placement and the pattern
law are arbitrary and the final decoder sees only the erasure flags.
-/

open Finset

namespace PatternLoss

variable {Ω ι : Type} [Fintype Ω] [Fintype ι]
  (loss : Ω → Finset ι) (S : StabCode ι) {μ : Ω → ℝ}

open Classical in
/-- Total weight of erasures containing at least one supported logical Pauli. -/
noncomputable def erasureFailure (μ : Ω → ℝ) : ℝ :=
  ∑ a with ¬ S.CorrectsErasure (loss a), μ a

theorem failure_bounds (hμ : ∀ a, 0 ≤ μ a) (h₁ : ∑ a, μ a = 1) :
    1 - inverseClasses loss S μ ≤ erasureFailure loss S μ ∧
      erasureFailure loss S μ ≤ 2 * (1 - inverseClasses loss S μ) := by
  classical
  have he : 1 - inverseClasses loss S μ =
      ∑ a, μ a * (1 - ((2 : ℝ) ^ S.logicalCount (loss a))⁻¹) := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, h₁, inverseClasses]
  have h (a : Ω) :
      μ a * (1 - ((2 : ℝ) ^ S.logicalCount (loss a))⁻¹) ≤
        (if ¬ S.CorrectsErasure (loss a) then μ a else 0) ∧
      (if ¬ S.CorrectsErasure (loss a) then μ a else 0) ≤
        2 * (μ a * (1 - ((2 : ℝ) ^ S.logicalCount (loss a))⁻¹)) := by
    by_cases ha : S.CorrectsErasure (loss a)
    · simp [ha, (S.logicalCount_eq_zero_iff _).mpr ha]
    have hn := mt (S.logicalCount_eq_zero_iff _).mp ha
    have hl : 2 ≤ (2 : ℝ) ^ S.logicalCount (loss a) := by
      simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
        (show 1 ≤ S.logicalCount (loss a) by omega)
    have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hl
    rw [one_div] at hi
    have hp : 0 ≤ ((2 : ℝ) ^ S.logicalCount (loss a))⁻¹ := by positivity
    rw [ite_eq_left ha]
    constructor
    · linarith only [mul_nonneg (hμ a) hp]
    linarith only [mul_le_mul_of_nonneg_left hi (hμ a)]
  rw [he, erasureFailure, sum_filter, mul_sum]
  exact ⟨sum_le_sum fun a _ => (h a).1, sum_le_sum fun a _ => (h a).2⟩

variable [DecidableEq ι]

theorem erasureFailure_le {k : Type} [Fintype k] [DecidableEq k] (U : Encoder S.codeSpace k)
    {D : KrausFamily (ι → Option F2) k} (hd : D.IsTP)
    (hμ : ∀ a, 0 ≤ μ a) (h₁ : ∑ a, μ a = 1) :
    erasureFailure loss S μ ≤
      2 * (1 - fidelity loss μ (KrausFamily.single U.toMatrix) D) :=
  (failure_bounds loss S hμ h₁).2.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (fidelity_le loss hμ U hd) 1) (by norm_num))

theorem exists_fidelity_of_failure (hμ : ∀ a, 0 ≤ μ a) (h₁ : ∑ a, μ a = 1) :
    ∃ (U : Encoder S.codeSpace (Fin (2 ^ S.numLogical)))
      (D : KrausFamily (ι → Option F2) (Fin (2 ^ S.numLogical))), D.IsTP ∧
      1 - fidelity loss μ (KrausFamily.single U.toMatrix) D ≤ erasureFailure loss S μ := by
  obtain ⟨U⟩ := QCode.nonempty_encoder S.codeSpace
  rw [S.finrank_codeSpace] at U
  obtain ⟨D, hd, hf⟩ := (optimal_fidelity loss hμ U).1
  exact ⟨U, D, hd, by rw [hf]; exact (failure_bounds loss S hμ h₁).1⟩

variable {ν α : Type} [Fintype ν] [Fintype α] [DecidableEq α]
  {A : StabCode α} {T : StabCode ν} {w l d d' : ℕ}

/-- **Finite sparse coding reduction.** Place interleaved blocks anywhere
on the physical array. It is enough for the outer code to correct a single
set of bad blocks. Its law need not be independent. -/
theorem sparse_reduction (hμ : ∀ a, 0 ≤ μ a) (e : α × ν ↪ ι)
    (ha : A.HasBoundedChecks w l) (hw : 1 ≤ w) (hd : A.DistGE d) (ht : T.DistGE d')
    (B : Ω → Finset α) (hB : ∀ a, ∀ i ∉ B a,
      T.CorrectsErasure (univ.filter fun j => e (i, j) ∈ loss a)) :
    ∃ W : StabCode ι,
      W.HasBoundedChecks (max (w * Fintype.card ν) 1) (max (T.rank + T.numLogical * l) 1) ∧
      W.numLogical = A.numLogical * T.numLogical ∧ W.DistGE (d * d') ∧
      erasureFailure loss W μ ≤ erasureFailure B A μ := by
  classical
  obtain ⟨L⟩ := T.exists_logicalFrame
  obtain ⟨W, hW, hD, hK, hcount⟩ := StabCode.Padding.exists_placement e
    (StabCode.HasBoundedChecks.interleave L ha hw) (hd.interleave ht)
  refine ⟨W, hW, hK.trans (StabCode.numLogical_interleave _ _ _), hD, ?_⟩
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hμ a)
  intro a ha'
  refine mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp ha').2 ?_⟩
  rw [← W.logicalCount_eq_zero_iff, hcount, StabCode.logicalCount_eq_zero_iff]
  refine StabCode.CorrectsErasure.interleave L h (fun i hi => ?_)
  simpa only [mem_preimage] using hB a i hi

end PatternLoss
