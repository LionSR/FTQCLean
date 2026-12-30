/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Deleting overlapping blocks from a maximum of additive functions

A monotone XOS function with coefficients in `[0,1]` has an additive
lower bound tight at any specified point. If the size of block `i`
times its cost `p i` is at most `a` and the multiplicity is at most `b`,
the cost-weighted sum of squared decreases under block deletions is
at most `a*b` times the value at that point.

Compare the single-coordinate self-bounding property in Vondrák,
*A note on concentration of submodular functions*, arXiv:1005.2791,
Lemma 2.2. Here blocks can overlap and the bound is deterministic.
-/

namespace Finset

variable {ι κ : Type*} {c : Finset κ → ℝ}

/-- A maximum of additive scores with coefficients between zero and one.
Only one maximizing score is needed at each set. -/
def IsUnitXOS (c : Finset κ → ℝ) : Prop :=
  ∀ A, ∃ u : κ → ℝ, (∀ j, 0 ≤ u j) ∧ (∀ j, u j ≤ 1) ∧
    ∑ j ∈ A, u j = c A ∧ ∀ B, ∑ j ∈ B, u j ≤ c B

theorem isUnitXOS_card : IsUnitXOS (fun A : Finset κ => (A.card : ℝ)) :=
  fun _ => ⟨fun _ => 1, by simp, by simp, by simp, by simp⟩

namespace IsUnitXOS

variable (h : IsUnitXOS c)
include h

theorem nonneg (A) : 0 ≤ c A := by
  obtain ⟨_, hu, _, he, _⟩ := h A
  rw [← he]
  exact sum_nonneg (fun j _ => hu j)

theorem monotone : Monotone c := by
  intro A B hab
  obtain ⟨_, hu, _, he, hs⟩ := h A
  rw [← he]
  exact (sum_le_sum_of_subset_of_nonneg hab (fun j _ _ => hu j)).trans (hs B)

theorem capped {b : ℝ} (hb : 0 ≤ b) :
    IsUnitXOS (fun A => min (c A) b) := by
  classical
  intro A
  obtain ⟨u, hu, hw, he, hs⟩ := h A
  let t := if c A ≤ b then 1 else b / c A
  have ht : 0 ≤ t := by unfold t; split <;> [norm_num; exact div_nonneg hb (h.nonneg _)]
  have ht' : t ≤ 1 := by
    unfold t
    split
    · exact le_rfl
    · rename_i hn
      exact (div_le_one (hb.trans_lt (lt_of_not_ge hn))).2 (le_of_not_ge hn)
  have hsum : ∑ j ∈ A, t * u j = min (c A) b := by
    rw [← mul_sum, he]
    unfold t
    split
    · rename_i ha
      rw [one_mul, min_eq_left ha]
    · rename_i ha
      rw [div_mul_cancel₀ _ (hb.trans_lt (lt_of_not_ge ha)).ne', min_eq_right (le_of_not_ge ha)]
  refine ⟨fun j => if j ∈ A then t * u j else 0, fun j => ?_, fun j => ?_, ?_, fun B => ?_⟩
  · dsimp only
    split <;> [exact mul_nonneg ht (hu _); exact le_rfl]
  · dsimp only
    split <;> [exact (mul_le_of_le_one_left (hu _) ht').trans (hw _); exact zero_le_one]
  · exact (sum_congr rfl (fun j hj => ite_eq_left hj)).trans hsum
  · rw [← sum_filter, filter_mem_eq_inter]
    refine le_min ?_ ?_
    · refine (sum_le_sum fun j _ => mul_le_of_le_one_left (hu j) ht').trans ?_
      exact (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun j _ _ => hu j)).trans (hs _)
    · exact (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun j _ _ =>
        mul_nonneg ht (hu j))).trans (hsum.le.trans (min_le_right _ _))

variable [DecidableEq κ]

omit h in
private theorem drop_le {A : Finset κ} {u : κ → ℝ} (he : ∑ j ∈ A, u j = c A)
    (hs : ∀ B, ∑ j ∈ B, u j ≤ c B) (D : Finset κ) :
    c A - c (A \ D) ≤ ∑ j ∈ A ∩ D, u j := by
  rw [← he, ← sum_inter_add_sum_sdiff A D u]
  linarith only [hs (A \ D)]

theorem decrease_le (A D : Finset κ) : c A - c (A \ D) ≤ D.card := by
  obtain ⟨u, _, hw, he, hs⟩ := h A
  refine (drop_le he hs D).trans ?_
  refine (sum_le_sum fun j _ => hw j).trans ?_
  simp only [sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.2 (card_le_card inter_subset_right)

variable [Fintype ι] {a b : ℕ} {p : ι → ℝ}

/-- **Overlapping block deletion inequality.** Pay the maximum
weighted block size times the maximum multiplicity, irrespective of the
number of witnesses in the maximum. -/
theorem sum_sq_decrease_le (A : Finset κ) (D : ι → Finset κ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, p i * (D i).card ≤ a)
    (hb : ∀ j, #{i | j ∈ D i} ≤ b) :
    ∑ i, (c A - c (A \ D i)) ^ 2 * p i ≤ (a : ℝ) * b * c A := by
  obtain ⟨u, hu, _, he, hs⟩ := h A
  have ht (i) : (c A - c (A \ D i)) ^ 2 * p i ≤
      (a : ℝ) * ∑ j ∈ A, if j ∈ D i then u j else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, sq, mul_comm _ (p i), ← mul_assoc]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left (h.decrease_le _ _) (hp i)).trans (hw i))
      (drop_le he hs _) (sub_nonneg.2 (h.monotone sdiff_subset)) (Nat.cast_nonneg _)
  refine (sum_le_sum (fun i _ => ht i)).trans ?_
  rw [← mul_sum, sum_comm, mul_assoc, ← he, mul_sum (a := (b : ℝ))]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hb j)) (hu j)

/-- A threshold filter can vary only on outcomes within one block
of passing. Capping charges only the threshold itself. -/
theorem sum_sq_threshold_le (A : Finset κ) (D : ι → Finset κ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, p i * (D i).card ≤ a)
    (ha : ∀ i, (D i).card ≤ a) (hb : ∀ j, #{i | j ∈ D i} ≤ b)
    {z : ℝ} (hz : 0 ≤ z) :
    let f := fun B => z - min (c B) z
    ∑ i, (f A - f (A \ D i)) ^ 2 * p i ≤
      if c A < z + a then (a : ℝ) * b * min (c A) z else 0 := by
  intro f
  split
  · simp only [f, sub_sub_sub_cancel_left, sub_sq_comm (min (c (_ \ _)) z)]
    exact (h.capped hz).sum_sq_decrease_le A D hp hw hb
  · rename_i hn
    have hA : z ≤ c A := by linarith [Nat.cast_nonneg (α := ℝ) a]
    refine sum_nonpos fun i _ => ?_
    have ht := (h.decrease_le A (D i)).trans (Nat.cast_le.2 (ha i))
    have hD : z ≤ c (A \ D i) := by linarith
    simp [f, min_eq_right hA, min_eq_right hD]

end IsUnitXOS

end Finset
