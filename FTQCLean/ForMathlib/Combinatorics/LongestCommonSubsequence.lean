/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.List.Basic
import Mathlib.Order.MinMax

/-!
# Longest common subsequence by dynamic programming

The textbook `O(mn)` dynamic program for the longest common subsequence of two lists is

* `lcs [] ys = lcs xs [] = 0`;
* `lcs (a :: as) (a :: bs) = lcs as bs + 1`;
* `lcs (a :: as) (b :: bs) = max (lcs as (b :: bs)) (lcs (a :: as) bs)` for `a ≠ b`.

**Theorem.**  `lcs xs ys` is the length of a longest common sublist of `xs` and `ys`:

* `exists_common`: some common sublist has length `lcs xs ys`;
* `length_le_lcs`: every common sublist has length at most `lcs xs ys`.

The key fact (`sublist_of_cons_sublist_cons`) is that `c :: zs <+ a :: as` forces `zs <+ as`,
and even `c :: zs <+ as` when `c ≠ a`.
-/

open List

namespace LCS

variable {α : Type*} [DecidableEq α]

/-- The LCS dynamic program. -/
def lcs : List α → List α → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => if a = b then lcs as bs + 1 else max (lcs as (b :: bs)) (lcs (a :: as) bs)

@[simp] lemma lcs_nil_left (ys : List α) : lcs [] ys = 0 := by cases ys <;> rw [lcs]

@[simp] lemma lcs_nil_right (xs : List α) : lcs xs [] = 0 := by cases xs <;> rw [lcs]

lemma lcs_cons_cons (a b : α) (as bs : List α) :
    lcs (a :: as) (b :: bs) =
      if a = b then lcs as bs + 1 else max (lcs as (b :: bs)) (lcs (a :: as) bs) := by
  rw [lcs]

omit [DecidableEq α] in
lemma sublist_of_cons_sublist_cons {c a : α} {zs as : List α} (h : c :: zs <+ a :: as) :
    zs <+ as := by
  cases h with
  | cons _ h => exact (List.sublist_cons_self c zs).trans h
  | cons_cons _ h => exact h

omit [DecidableEq α] in
lemma cons_sublist_of_ne {c a : α} {zs as : List α} (h : c :: zs <+ a :: as) (hne : c ≠ a) :
    c :: zs <+ as := by
  cases h with
  | cons _ h => exact h
  | cons_cons _ _ => exact absurd rfl hne

/-- **Optimality.**  Every common sublist has length at most `lcs xs ys`. -/
theorem length_le_lcs : ∀ (xs ys zs : List α), zs <+ xs → zs <+ ys → zs.length ≤ lcs xs ys
  | [], _, zs, hx, _ => by simp [List.sublist_nil.1 hx]
  | _ :: _, [], zs, _, hy => by simp [List.sublist_nil.1 hy]
  | _ :: _, _ :: _, [], _, _ => Nat.zero_le _
  | a :: as, b :: bs, c :: zs, hx, hy => by
    rw [lcs_cons_cons]
    split_ifs with hab
    · subst hab
      have := length_le_lcs as bs zs (sublist_of_cons_sublist_cons hx)
        (sublist_of_cons_sublist_cons hy)
      simpa using this
    · by_cases hca : c = a
      · subst hca
        have hcb : c ≠ b := hab
        exact le_max_of_le_right
          (length_le_lcs (c :: as) bs (c :: zs) hx (cons_sublist_of_ne hy hcb))
      · exact le_max_of_le_left
          (length_le_lcs as (b :: bs) (c :: zs) (cons_sublist_of_ne hx hca) hy)
termination_by xs ys _ _ _ => xs.length + ys.length

/-- **Soundness.**  Some common sublist has length exactly `lcs xs ys`. -/
theorem exists_common : ∀ (xs ys : List α),
    ∃ zs : List α, zs <+ xs ∧ zs <+ ys ∧ zs.length = lcs xs ys
  | [], _ => ⟨[], List.nil_sublist _, List.nil_sublist _, by simp⟩
  | _ :: _, [] => ⟨[], List.nil_sublist _, List.nil_sublist _, by simp⟩
  | a :: as, b :: bs => by
    rw [lcs_cons_cons]
    split_ifs with hab
    · subst hab
      obtain ⟨zs, h1, h2, h3⟩ := exists_common as bs
      exact ⟨a :: zs, h1.cons_cons a, h2.cons_cons a, by simp [h3]⟩
    · rcases le_total (lcs as (b :: bs)) (lcs (a :: as) bs) with h | h
      · obtain ⟨zs, h1, h2, h3⟩ := exists_common (a :: as) bs
        exact ⟨zs, h1, h2.cons b, by rw [h3, max_eq_right h]⟩
      · obtain ⟨zs, h1, h2, h3⟩ := exists_common as (b :: bs)
        exact ⟨zs, h1.cons a, h2, by rw [h3, max_eq_left h]⟩
termination_by xs ys => xs.length + ys.length

/-- `lcs` is symmetric. -/
theorem lcs_comm (xs ys : List α) : lcs xs ys = lcs ys xs := by
  obtain ⟨z₁, h₁, h₂, h₃⟩ := exists_common xs ys
  obtain ⟨z₂, h₄, h₅, h₆⟩ := exists_common ys xs
  exact le_antisymm (h₃ ▸ length_le_lcs ys xs z₁ h₂ h₁) (h₆ ▸ length_le_lcs xs ys z₂ h₅ h₄)

/-- `lcs xs ys ≤ min |xs| |ys|`. -/
theorem lcs_le_length (xs ys : List α) : lcs xs ys ≤ min xs.length ys.length := by
  obtain ⟨zs, h1, h2, h3⟩ := exists_common xs ys
  rw [← h3]
  exact le_min h1.length_le h2.length_le

/-- `lcs xs xs = |xs|`. -/
theorem lcs_self (xs : List α) : lcs xs xs = xs.length :=
  le_antisymm ((lcs_le_length xs xs).trans (min_le_left _ _))
    (length_le_lcs xs xs xs (List.Sublist.refl xs) (List.Sublist.refl xs))

/-- `lcs xs ys = |xs|` iff `xs` is a sublist of `ys`. -/
theorem lcs_eq_length_iff (xs ys : List α) : lcs xs ys = xs.length ↔ xs <+ ys := by
  constructor
  · intro h
    obtain ⟨zs, h1, h2, h3⟩ := exists_common xs ys
    have : zs = xs := h1.eq_of_length (h3.trans h)
    exact this ▸ h2
  · intro h
    exact le_antisymm ((lcs_le_length xs ys).trans (min_le_left _ _))
      (length_le_lcs xs ys xs (List.Sublist.refl xs) h)

end LCS
