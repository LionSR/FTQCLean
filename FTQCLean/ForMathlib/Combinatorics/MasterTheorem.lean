/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The master theorem for divide-and-conquer recurrences

A recurrence `T(n) ≤ a T(n / b) + c nᵈ` on the powers `n = bᵏ` becomes, for `S k = T(bᵏ)` and
`B = bᵈ`, the linear recursion `S (k + 1) ≤ a S k + c Bᵏ⁺¹`. Unrolling it
(`MasterTheorem.unroll`) gives `S k ≤ aᵏ S 0 + c ∑_{i<k} aⁱ Bᵏ⁻ⁱ`, and summing the geometric
series gives the three regimes:

* `MasterTheorem.case_leaf`: if `a < B` (the root dominates), `S k ≤ (S 0⁺ + c B / (B - a)) Bᵏ`,
  i.e. `T(n) = O(nᵈ)`;
* `MasterTheorem.case_balanced`: if `a = B`, `S k ≤ (S 0 + c k) Bᵏ`, i.e.
  `T(n) = O(nᵈ log n)`;
* `MasterTheorem.case_root`: if `a > B` (the leaves dominate), `S k ≤ (S 0⁺ + c B / (a - B)) aᵏ`,
  i.e. `T(n) = O(n^{log_b a})` (`MasterTheorem.pow_eq_rpow_logb`).

Examples: merge sort (`a = b = 2`, `d = 1`) is `O(n log n)`; Karatsuba (`a = 3`, `b = 2`,
`d = 1`) is `O(n^{log₂ 3})`.
-/

open Finset

namespace MasterTheorem

variable {S : ℕ → ℝ} {a B c : ℝ}

/-- Unrolling the recursion. -/
theorem unroll (ha : 0 ≤ a) (hS : ∀ k, S (k + 1) ≤ a * S k + c * B ^ (k + 1)) (k : ℕ) :
    S k ≤ a ^ k * S 0 + c * ∑ i ∈ range k, a ^ i * B ^ (k - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsum : ∑ i ∈ range (k + 1), a ^ i * B ^ (k + 1 - i) =
        a * ∑ i ∈ range k, a ^ i * B ^ (k - i) + B ^ (k + 1) := by
      rw [sum_range_succ', mul_sum]
      simp only [pow_zero, one_mul, Nat.sub_zero]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      rw [show k + 1 - (i + 1) = k - i by omega, pow_succ]
      ring
    calc S (k + 1) ≤ a * S k + c * B ^ (k + 1) := hS k
      _ ≤ a * (a ^ k * S 0 + c * ∑ i ∈ range k, a ^ i * B ^ (k - i)) + c * B ^ (k + 1) := by
          gcongr
      _ = _ := by rw [hsum, pow_succ]; ring

/-- A geometric sum with ratio in `[0, 1)` is at most `1 / (1 - x)`. -/
theorem geom_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    ∑ i ∈ range k, x ^ i ≤ 1 / (1 - x) := by
  rw [le_div_iff₀ (by linarith)]
  have h := geom_sum_mul x k
  have : 0 ≤ x ^ k := pow_nonneg hx0 k
  nlinarith

/-- **Root-dominated regime** `a < B`. -/
theorem case_leaf (ha : 0 ≤ a) (hc : 0 ≤ c) (haB : a < B)
    (hS : ∀ k, S (k + 1) ≤ a * S k + c * B ^ (k + 1)) (k : ℕ) :
    S k ≤ (max (S 0) 0 + c * B / (B - a)) * B ^ k := by
  have hB : 0 < B := lt_of_le_of_lt ha haB
  have h := unroll ha hS k
  have hsum : ∑ i ∈ range k, a ^ i * B ^ (k - i) ≤ B / (B - a) * B ^ k := by
    have e : ∀ i ∈ range k, a ^ i * B ^ (k - i) = B ^ k * (a / B) ^ i := fun i hi => by
      have hik : i ≤ k := (mem_range.mp hi).le
      rw [div_pow, mul_div_assoc', eq_div_iff (pow_pos hB i).ne', mul_assoc, ← pow_add,
        Nat.sub_add_cancel hik, mul_comm]
    rw [sum_congr rfl e, ← mul_sum]
    have := geom_le (div_nonneg ha hB.le) ((div_lt_one hB).mpr haB) k
    have hBa : B - a ≠ 0 := by linarith
    rw [show (1 : ℝ) / (1 - a / B) = B / (B - a) by field_simp] at this
    · calc B ^ k * ∑ i ∈ range k, (a / B) ^ i ≤ B ^ k * (B / (B - a)) :=
            mul_le_mul_of_nonneg_left this (pow_nonneg hB.le k)
        _ = B / (B - a) * B ^ k := mul_comm _ _
  have hak : a ^ k ≤ B ^ k := pow_le_pow_left₀ ha haB.le k
  have h0 : a ^ k * S 0 ≤ max (S 0) 0 * B ^ k := by
    calc a ^ k * S 0 ≤ a ^ k * max (S 0) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _)
          (pow_nonneg ha k)
      _ ≤ B ^ k * max (S 0) 0 := mul_le_mul_of_nonneg_right hak (le_max_right _ _)
      _ = max (S 0) 0 * B ^ k := mul_comm _ _
  calc S k ≤ a ^ k * S 0 + c * ∑ i ∈ range k, a ^ i * B ^ (k - i) := h
    _ ≤ max (S 0) 0 * B ^ k + c * (B / (B - a) * B ^ k) := by gcongr
    _ = (max (S 0) 0 + c * B / (B - a)) * B ^ k := by ring

/-- **Balanced regime** `a = B`. -/
theorem case_balanced (ha : 0 ≤ a) (hS : ∀ k, S (k + 1) ≤ a * S k + c * a ^ (k + 1)) (k : ℕ) :
    S k ≤ (S 0 + c * k) * a ^ k := by
  have h := unroll ha hS k
  have hsum : ∑ i ∈ range k, a ^ i * a ^ (k - i) = k * a ^ k := by
    rw [sum_congr rfl fun i hi => by
      rw [← pow_add, Nat.add_sub_cancel' (mem_range.mp hi).le], sum_const, card_range,
      nsmul_eq_mul]
  rw [hsum] at h
  linarith

/-- **Leaf-dominated regime** `a > B`. -/
theorem case_root (hB : 0 ≤ B) (hc : 0 ≤ c) (haB : B < a)
    (hS : ∀ k, S (k + 1) ≤ a * S k + c * B ^ (k + 1)) (k : ℕ) :
    S k ≤ (S 0 + c * B / (a - B)) * a ^ k := by
  have ha : 0 < a := lt_of_le_of_lt hB haB
  have h := unroll ha.le hS k
  have hsum : ∑ i ∈ range k, a ^ i * B ^ (k - i) ≤ B / (a - B) * a ^ k := by
    rcases k.eq_zero_or_pos with rfl | hk
    · simp only [range_zero, sum_empty, pow_zero, mul_one]
      exact div_nonneg hB (by linarith)
    have e : ∀ i ∈ range k, a ^ i * B ^ (k - i) = a ^ k * ((B / a) * (B / a) ^ (k - 1 - i)) :=
      fun i hi => by
        have hik : i < k := mem_range.mp hi
        rw [← pow_succ', show k - 1 - i + 1 = k - i by omega, div_pow, mul_div_assoc',
          eq_div_iff (pow_ne_zero _ ha.ne'),
          show a ^ k = a ^ i * a ^ (k - i) by rw [← pow_add]; congr 1; omega]
        ring
    rw [sum_congr rfl e, ← mul_sum, ← mul_sum, sum_range_reflect (fun j => (B / a) ^ j) k]
    have := geom_le (div_nonneg hB ha.le) ((div_lt_one ha).mpr haB) k
    have haB' : a - B ≠ 0 := by linarith
    rw [show (1 : ℝ) / (1 - B / a) = a / (a - B) by field_simp] at this
    calc a ^ k * ((B / a) * ∑ j ∈ range k, (B / a) ^ j) ≤ a ^ k * ((B / a) * (a / (a - B))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity))
            (by positivity)
      _ = B / (a - B) * a ^ k := by field_simp
  calc S k ≤ a ^ k * S 0 + c * ∑ i ∈ range k, a ^ i * B ^ (k - i) := h
    _ ≤ a ^ k * S 0 + c * (B / (a - B) * a ^ k) := by gcongr
    _ = (S 0 + c * B / (a - B)) * a ^ k := by ring

/-- The leaf count `aᵏ` at `n = bᵏ` is `n ^ (log_b a)`. -/
theorem pow_eq_rpow_logb {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b ≠ 1) (k : ℕ) :
    a ^ k = (b ^ k) ^ Real.logb b a := by
  rw [← Real.rpow_natCast b k, ← Real.rpow_mul hb.le, mul_comm, Real.rpow_mul hb.le,
    Real.rpow_logb hb hb1 ha, Real.rpow_natCast]

end MasterTheorem
