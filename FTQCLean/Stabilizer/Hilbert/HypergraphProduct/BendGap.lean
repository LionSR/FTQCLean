/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.BendCost

/-!
# When is the line count exact?

The matching correction is either zero or at least a central binomial
coefficient. At odd distance a purely classical existence condition
distinguishes the two cases.
-/

open Finset Matrix CSSCode Edmonds

namespace HGP

variable {R I S J : Type} {H : Matrix R I F2} {K : Matrix S J F2} {d t : ℕ}
variable [Fintype I] [Fintype J] [Fintype R] [Fintype S]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq S]

theorem HasBend.matching_min (hb : HasBend H K d)
    (hd : (hgp H K).toStabCode.DistGE d) (he : d + 1 = 2 * t) (ht : 2 ≤ t) :
    (d - 1).choose (t - 1) ≤ matchingNumber (bendGraph (hgp H K).toStabCode t) := by
  rcases hb with (h | h) | (h | h) <;> obtain ⟨D⟩ := h
  · apply D.matching_min grid_refl ht he
    exact (short_region_iff hd (D.card_path _).le).mpr
      (.inl (.inl (.inr ⟨D, D.path_subset_iff.mp le_rfl⟩)))
  · apply D.matching_min grid_reverse ht he
    exact (short_region_iff hd (D.card_path _).le).mpr
      (.inl (.inr (.inr ⟨D, D.path_subset_iff.mp le_rfl⟩)))
  · apply D.matching_min grid_swap ht he
    exact (short_region_iff hd (D.card_path _).le).mpr
      (.inr (.inl (.inr ⟨D, D.path_subset_iff.mp le_rfl⟩)))
  · apply D.matching_min grid_exchange ht he
    exact (short_region_iff hd (D.card_path _).le).mpr
      (.inr (.inr (.inr ⟨D, D.path_subset_iff.mp le_rfl⟩)))

/-- At odd distance a single admissible bend already forces an
exponential-in-distance increase over the line count. -/
theorem leadingRisk_gap (hd : (hgp H K).toStabCode.DistGE d) (he : d + 1 = 2 * t)
    (ht : 2 ≤ t) (hb : HasBend H K d) :
    (lineLoss H K t : ℝ) + (d - 1).choose (t - 1) ≤ (hgp H K).toStabCode.leadingRisk t := by
  rw [leadingRisk_eq hd he.ge ht]
  exact add_le_add_right (Nat.cast_le.mpr (hb.matching_min hd he ht)) _

/-- **Exact criterion for the classical line formula.** This includes
the even-distance case without any condition on the checks. -/
theorem leadingRisk_eq_lineLoss_iff (hd : (hgp H K).toStabCode.DistGE d)
    (ht : 2 * t ≤ d + 1) (ht₀ : 2 ≤ t) :
    (hgp H K).toStabCode.leadingRisk t = lineLoss H K t ↔
      ¬ (d + 1 = 2 * t ∧ HasBend H K d) := by
  refine ⟨fun h ⟨he, hb⟩ => ?_, leadingRisk_eq_lineLoss hd ht ht₀⟩
  have hp := Nat.choose_pos (by omega : t - 1 ≤ d - 1)
  have hu := leadingRisk_gap hd he ht₀ hb
  rw [h] at hu
  exact (lt_add_of_pos_right _ (Nat.cast_pos.mpr hp)).not_ge hu

end HGP
