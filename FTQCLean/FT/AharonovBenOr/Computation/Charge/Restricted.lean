/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Weight

/-!
# Signed estimates for a nonmonotone predicate on a physical neighborhood
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open SignedClock PhysicalClock RecordChronology

variable {N : Type} {δ : ℝ}

variable [DecidableEq J] [Fintype J] [AddCommGroup N]
    {H : Finset J} {g : Gauge N} {W : Finset J → N}

theorem Weighted.restricted (h : Weighted g W H δ) (hq : 0 ≤ δ)
    (hq1 : δ ≤ 1) (C : Finset J) (t : ℕ) (P : Finset J → Prop) [DecidablePred P]
    (hP : ∀ F, P F ↔ P (F ∩ C)) (ht : ∀ F, P F → t ≤ mass H F) :
    g.size (∑ F with P F, W F) ≤ 4 ^ C.card * δ ^ t := by
  have he : (∑ X ∈ C.powerset with P X, ∑ F with F ∩ C = X, W F) =
      ∑ F with P F, W F := by
    rw [sum_fiberwise_eq_sum_filter]
    congr 1
    ext F
    simp [← hP F]
  have hc : ((C.powerset.filter P).card : ℝ) ≤ (2 : ℝ) ^ C.card := by
    exact_mod_cast (card_filter_le C.powerset P).trans (card_powerset C).le
  rw [← he]
  refine (g.sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _X ∈ C.powerset with P _X, 2 ^ C.card * δ ^ t := by
      apply sum_le_sum
      intro X hx
      apply (h.exact C X).trans
      have hY : ((Icc X C).card : ℝ) ≤ (2 : ℝ) ^ C.card := by
        have hsub : Icc X C ⊆ C.powerset := fun Y hy => mem_powerset.mpr (mem_Icc.mp hy).2
        exact_mod_cast (card_le_card hsub).trans (card_powerset C).le
      calc
        _ ≤ ∑ _Y ∈ Icc X C, δ ^ t := sum_le_sum fun Y hy =>
          pow_le_pow_of_le_one hq hq1
            ((ht X (mem_filter.mp hx).2).trans (mass_mono (mem_Icc.mp hy).1))
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hY (by positivity)
    _ ≤ (2 : ℝ) ^ C.card * (2 ^ C.card * δ ^ t) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
