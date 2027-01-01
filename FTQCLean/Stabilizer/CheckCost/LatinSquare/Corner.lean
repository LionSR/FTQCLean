/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.LatinSquare.Checks
import FTQCLean.Stabilizer.CheckCost.Layouts.SparseLayout

/-!
# A single square with one extra site

Add a common site carrying X, Z and Y for the three classes of
Latin rows. Every pair from different classes meets at just one
ordinary site, so this common site cancels the commutator. Its
three labels are distinct from all ordinary labels. This gives
pure distance three on `b²+1` sites for every integer `b ≥ 2`,
with `3b` checks of weight `b+1`.
-/

open Finset

namespace Symp.Checks.Latin

variable {X : Type*} [AddCommGroup X]

private theorem pair_onto {k l : Fin 3} (h : k ≠ l) (a b : X) :
    ∃ z, address k z = a ∧ address l z = b := by
  fin_cases k <;> fin_cases l <;> try contradiction
  · exact ⟨(a, b), rfl, rfl⟩
  · exact ⟨(a, b - a), rfl, add_sub_cancel _ _⟩
  · exact ⟨(b, a), rfl, rfl⟩
  · exact ⟨(b - a, a), rfl, sub_add_cancel _ _⟩
  · exact ⟨(b, a - b), add_sub_cancel _ _, rfl⟩
  exact ⟨(a - b, b), sub_add_cancel _ _, rfl⟩

/-- Every pair of rows from different classes meets exactly once. -/
theorem meet {j k : Row 1 X} (h : j.1.2 ≠ k.1.2) :
    ∃! w, label j.1 w = j.2 ∧ label k.1 w = k.2 := by
  obtain ⟨z, hj, hk⟩ := pair_onto h j.2 k.2
  refine ⟨fun _ => z, ⟨hj, hk⟩, fun w hw => ?_⟩
  have aux : ∀ a b : Fin 3, a ≠ b → ∃ t, ∀ i, color i t = 1 → i = a ∨ i = b := by
    decide +kernel
  obtain ⟨t, ht⟩ := aux _ _ h
  funext i
  apply pair_eq t
  intro l hl
  rcases ht l hl with rfl | rfl
  · rw [Subsingleton.elim i j.1.1]
    exact hw.1.trans hj.symm
  rw [Subsingleton.elim i k.1.1]
  exact hw.2.trans hk.symm

/-- The single high-degree column. -/
def corner (j : Row 1 X) : Symp Unit F2 := mk (fun _ => xx j.1.2) (fun _ => zz j.1.2)

omit [AddCommGroup X] in
theorem corner_entry (t : Fin 3) (j : Row 1 X) :
    columns corner ((), t) j = color j.1.2 t := by fin_cases t <;> rfl

omit [AddCommGroup X] in
theorem corner_separate [Nonempty X] : Separate (corner (X := X)) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  constructor
  · rintro ⟨⟨⟩, t⟩ h
    obtain ⟨k, hk⟩ := color_nonzero t
    have := congrFun h ((0, k), x)
    simp [corner_entry, hk] at this
  rintro ⟨⟨⟩, t⟩ ⟨⟨⟩, u⟩ h
  refine Prod.ext rfl (color_injective (funext fun k => ?_))
  simpa only [corner_entry] using congrFun h ((0, k), x)

omit [AddCommGroup X] in
theorem corner_weight (j : Row 1 X) : weight (corner j) = 1 := by
  have hh : ∀ k, xx k ≠ 0 ∨ zz k ≠ 0 := by decide +kernel
  have he : support (corner j) = univ := by ext i; simp [corner, mem_support, hh]
  simp [weight, he]

variable [DecidableEq X] [Fintype X]

/-- Check family for the augmented Latin square. -/
def square (j : Row 1 X) := sumElim (checks j) (corner j)

omit [Fintype X] in
theorem square_separate [Finite X] [Nontrivial X] : Separate (square (X := X)) := by
  let := Fintype.ofFinite X
  apply Separate.join (separate (by decide)) corner_separate
  rintro ⟨w, t⟩ ⟨⟨⟩, u⟩ h
  obtain ⟨k, hk⟩ := color_nonzero u
  obtain ⟨a, ha⟩ := exists_ne (label (0, k) w)
  have := congrArg (((0, k), a) ∈ ·) h
  simp [labels, entry, corner_entry, hk, ha.symm] at this

theorem square_commute (j k : Row 1 X) : form (square j) (square k) = 0 := by
  rw [square, square, form_sumElim, form_eq_add, form_eq_add, dotProduct, dotProduct,
    ← sum_add_distrib]
  simp only [checks, corner, x_mk, z_mk, dotProduct, Fintype.sum_unique]
  by_cases h : j.1.2 = k.1.2
  · rw [h, F2.add_self, add_zero]
    refine sum_eq_zero fun i _ => ?_
    split_ifs <;> simp [F2.add_self]
  obtain ⟨w, hw, hu⟩ := meet h
  rw [sum_eq_single_of_mem w (mem_univ _) (fun i _ hi => ?_)]
  · simp [hw, F2.add_self]
  by_cases hj : label j.1 i = j.2
  · have hk : label k.1 i ≠ k.2 := fun hh => hi (hu i ⟨hj, hh⟩)
    simp [hk]
  simp [hj]

theorem square_weight (j : Row 1 X) : weight (square j) = Fintype.card X + 1 := by
  rw [square, weight_sumElim, corner_weight]
  congr 1
  apply Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := X))
  simpa only [mul_one, sq] using row_load j

/-- **One-square construction.** Every alphabet size works.
The check count bounds the rank, with no independence required. -/
theorem square_code {b : ℕ} (hb : 2 ≤ b) :
    ∃ (S : StabCode (Fin (b ^ 2 + 1))) (M : Fin (3 * b) → Pauli (Fin (b ^ 2 + 1))),
      S.IsGeneratedBy M ∧ S.DistGE 3 ∧ ¬ S.IsDegenerateFor 1 ∧
      b ^ 2 + 1 ≤ S.numLogical + 3 * b ∧ ∀ j, (M j).weight = b + 1 := by
  let : NeZero b := ⟨by omega⟩
  let : Nontrivial (Fin b) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have hn : Fintype.card (Site 1 (Fin b) ⊕ Unit) = Fintype.card (Fin (b ^ 2 + 1)) := by
    rw [Fintype.card_sum, site_card, Fintype.card_fin, Fintype.card_fin, mul_one]; rfl
  have hr : Fintype.card (Fin (3 * b)) = Fintype.card (Row 1 (Fin b)) := by
    rw [row_card, Fintype.card_fin, Fintype.card_fin, mul_one]
  obtain ⟨S, M, hm, hd, hp, hw, _⟩ := (square_separate (X := Fin b)).numbered square_commute
    (Fintype.equivOfCardEq hn) (Fintype.equivOfCardEq hr)
  refine ⟨S, M, hm, hd, hp, ?_, fun j => (hw j).trans (by rw [square_weight, Fintype.card_fin])⟩
  have := S.rank_add_numLogical
  have hh := hm.rank_le_card
  rw [Fintype.card_fin] at this hh
  omega

end Symp.Checks.Latin
