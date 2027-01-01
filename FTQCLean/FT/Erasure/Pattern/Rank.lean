/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.DisjointPairing
import FTQCLean.Stabilizer.ErrorStructure.Erasure.ErasureRank

/-!
# Rank comparison for arbitrary paired erasure laws

The rank identity is linear in the law of the erasures. A disjoint
pairing turns it into a capacity bound. A conditional marginal bound η
improves the leakage estimate by 1 − η times the mean surviving rank.
-/

open Finset

namespace PatternLoss

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω] (loss : Ω → Finset ι) (S : StabCode ι)

/-- Expected logical Pauli bits supported on the lost sites. -/
noncomputable def meanLogical (w : Ω → ℝ) : ℝ :=
  ∑ a, w a * S.logicalCount (loss a)

variable [DecidableEq ι]

/-- Mean dimension of the stabilizer supported on the survivors. -/
noncomputable def meanSurviving (w : Ω → ℝ) : ℝ :=
  ∑ a, w a * S.stabilizerCount (loss a)ᶜ

theorem meanLogical_eq {w : Ω → ℝ} (hw : ∑ a, w a = 1) :
    meanLogical loss S w =
      S.numLogical - (Fintype.card ι : ℝ) + 2 * (∑ a, w a * (loss a).card) +
      meanSurviving loss S w - ∑ a, w a * S.stabilizerCount (loss a) := by
  have hpoint (a : Ω) :
      (S.logicalCount (loss a) : ℝ) + S.rank + S.stabilizerCount (loss a) =
        2 * (loss a).card + (S.stabilizerCount (loss a)ᶜ : ℝ) := by
    exact_mod_cast S.logicalCount_add_rank_add_stabilizerCount (loss a)
  have hk : (S.rank : ℝ) + S.numLogical = Fintype.card ι := by
    exact_mod_cast S.rank_add_numLogical
  have h := sum_congr (s₁ := univ) rfl fun a _ => congrArg (w a * ·) (hpoint a)
  simp only [mul_add, sum_add_distrib] at h
  rw [← sum_mul, hw, one_mul] at h
  unfold meanLogical meanSurviving
  rw [mul_sum]
  simp_rw [← mul_assoc (2 : ℝ), mul_comm (2 : ℝ) (w _), mul_assoc]
  linarith

/-- Conditional marginal comparison. Taking η = 1 always works for a
disjoint pairing. Smaller values exploit sparse generators. -/
theorem meanLogical_ge {w : Ω → ℝ} (hw : ∑ a, w a = 1)
    {Q : ErasurePairing loss w} {η : ℝ} (hq : Q.MarginalLE η) :
    S.numLogical - (Fintype.card ι : ℝ) + 2 * (∑ a, w a * (loss a).card) +
      (1 - η) * meanSurviving loss S w ≤ meanLogical loss S w := by
  have h := Q.sum_supermodular_le hq (f := fun E => (S.stabilizerCount E : ℝ))
    (by simp) (fun _ _ he => Nat.cast_le.2 (S.stabilizerCount_mono he))
    (fun A B => by exact_mod_cast S.stabilizerCount_supermodular A B)
  rw [meanLogical_eq loss S hw]
  unfold meanSurviving
  linarith only [h]

end PatternLoss
