/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The largest second moment at a bounded load

When each entry is at most `q`, the sum of squares at fixed
total `H ∈ [q, 2q]` is at most `q² + (H-q)²`. The proof only
uses the largest entry when it exceeds half the total.
-/

namespace Finset

variable {ι : Type*} {s : Finset ι} {f : ι → ℕ} {q : ℕ}

/-- Quadratic bound, written without truncated subtraction.
It remains valid beyond the range where it is sharp. -/
theorem sum_sq_add_le_of_cap (h : ∀ i ∈ s, f i ≤ q) :
    ∑ i ∈ s, f i ^ 2 + 2 * q * ∑ i ∈ s, f i ≤
      2 * q ^ 2 + (∑ i ∈ s, f i) ^ 2 := by
  classical
  let H := ∑ i ∈ s, f i
  change (∑ i ∈ s, f i ^ 2) + 2 * q * H ≤ 2 * q ^ 2 + H ^ 2
  by_cases hh : ∀ i ∈ s, 2 * f i ≤ H
  · have he : 2 * (∑ i ∈ s, f i ^ 2) ≤ H ^ 2 := by
      rw [mul_sum, sq H]
      change _ ≤ H * (∑ i ∈ s, f i)
      rw [mul_sum]
      exact sum_le_sum fun i hi => by rw [sq, ← mul_assoc]; exact Nat.mul_le_mul_right _ (hh i hi)
    nlinarith [sq_nonneg ((H : ℤ) - 2 * q)]
  push Not at hh
  obtain ⟨i, hi, ht⟩ := hh
  let R := ∑ j ∈ s.erase i, f j
  have he : f i + R = H := add_sum_erase _ _ hi
  have hi' := h i hi
  have hr : R ≤ q := by omega
  have hu : ∑ j ∈ s.erase i, f j ^ 2 ≤ R ^ 2 :=
    sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.zero_le _
  rw [← add_sum_erase _ _ hi, ← he]
  have hq := Nat.mul_le_mul_right R hi'
  have ha := Nat.mul_le_mul_right q hi'
  have hb := Nat.mul_le_mul_left (q - f i) hr
  rw [Nat.sub_mul, Nat.sub_mul] at hb
  nlinarith

end Finset
