/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingBound.CrudeBases
import FTQCLean.ForMathlib.Combinatorics.PermCount
import Mathlib.Data.Nat.Choose.Sum

/-!
# Volumes after deleting sites

Two finite estimates for the short end of the degenerate Hamming
bound. In the transition region `6t-1 ≤ n < 8t-1` and `t ≥ 3`,
deleting `2t` sites at least halves the Hamming ball. With zero
logical qubits a different estimate works even below the Rains
length, including when the radius exceeds the block length.
-/

open Finset QHBCrude

namespace QCode

variable {t m n : ℕ}

/-- Geometric tail estimate. Each previous shell is at most one ninth
as large as the next in this range. -/
theorem eight_mul_volume_le (h : 4 * t ≤ m + 1) :
    8 * volume t m ≤ 9 * (3 ^ t * m.choose t) := by
  induction t with
  | zero => simp [volume]
  | succ t ih =>
    have hw : 9 * w t m ≤ w (t + 1) m := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos t)
      refine le_trans ?_ (ratio_w m (t + 1) t le_rfl)
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have hi := ih (by omega)
    change 9 * (3 ^ t * m.choose t) ≤ 3 ^ (t + 1) * m.choose (t + 1) at hw
    rw [show volume (t + 1) m = volume t m + 3 ^ (t + 1) * m.choose (t + 1) from
      sum_range_succ _ _]
    omega

private theorem power_ratio (ht : 3 ≤ t) : 18 * 3 ^ t ≤ 8 * 4 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ, pow_succ]
    omega

/-- Comparing a truncated ball with the last shell at a larger
length. Reducing the length to three quarters at least halves
the volume for `t ≥ 3` and `m ≥ 4t-1`. -/
theorem two_mul_volume_le_of_four_mul_le (ht : 3 ≤ t) (hm : 4 * t ≤ m + 1)
    (hn : 4 * m ≤ 3 * n) : 2 * volume t m ≤ volume t n := by
  have hc : 4 ^ t * m.choose t ≤ 3 ^ t * n.choose t := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < m by omega) t)
    calc 4 ^ t * m.choose t * m ^ t = m.choose t * (4 * m) ^ t := by rw [mul_pow]; ring
      _ ≤ m.choose t * (3 * n) ^ t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
      _ = 3 ^ t * (m.choose t * n ^ t) := by rw [mul_pow]; ring
      _ ≤ 3 ^ t * (n.choose t * m ^ t) := Nat.mul_le_mul_left _
        (Nat.choose_mul_pow_le_choose_mul_pow_of_le (by omega) _)
      _ = _ := by ring
  have hlast : 3 ^ t * n.choose t ≤ volume t n :=
    single_le_sum (f := fun i => 3 ^ i * n.choose i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self t))
  have hratio := Nat.mul_le_mul_right (m.choose t) (power_ratio ht)
  rw [mul_assoc, mul_assoc] at hratio
  have := eight_mul_volume_le hm
  omega

/-- The short-length comparison in the all-radius degeneracy bound. -/
theorem two_mul_volume_sub_le (ht : 3 ≤ t) (hn : 6 * t ≤ n + 1)
    (hsmall : n ≤ 8 * t) : 2 * volume t (n - 2 * t) ≤ volume t n :=
  two_mul_volume_le_of_four_mul_le ht (by omega) (by omega)

theorem volume_zero_sites (t : ℕ) : volume t 0 = 1 := by
  rw [volume, sum_range_succ']
  simp

/-- Bound the support count by all subsets and the label count by
`3^t`. This estimate does not require `t ≤ n`. -/
theorem volume_le_mul_pow (t n : ℕ) : volume t n ≤ 3 ^ t * 2 ^ n := by
  have hc : ∑ i ∈ range (t + 1), n.choose i ≤ 2 ^ n := by
    rw [← Nat.sum_range_choose]
    rcases le_total t n with h | h
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
    · refine (sum_subset (range_mono (by omega : n + 1 ≤ t + 1)) ?_).symm.le
      intro i _ hi
      rw [mem_range] at hi
      exact Nat.choose_eq_zero_of_lt (by omega)
  refine le_trans ?_ (Nat.mul_le_mul_left (3 ^ t) hc)
  rw [mul_sum]
  exact sum_le_sum fun i hi => Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hi)))

/-- Volume estimate for blocks with no logical qubits. -/
theorem two_mul_volume_sub_le_pow (ht : 1 ≤ t) (hpos : 1 ≤ n)
    (hsmall : n + 1 < 8 * t) : 2 * volume t (n - 2 * t) ≤ 2 ^ n := by
  rcases le_or_gt n (2 * t) with hn | hn
  · rw [Nat.sub_eq_zero_of_le hn, volume_zero_sites, mul_one]
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hpos
  rcases (show t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl | rfl | h3
  · have : n ≤ 6 := by omega
    interval_cases n <;> decide
  · have : n ≤ 14 := by omega
    interval_cases n <;> decide
  have hp := power_ratio h3
  calc 2 * volume t (n - 2 * t) ≤ 2 * (3 ^ t * 2 ^ (n - 2 * t)) :=
        Nat.mul_le_mul_left _ (volume_le_mul_pow _ _)
    _ ≤ 4 ^ t * 2 ^ (n - 2 * t) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ n := by
      rw [show 4 = (2 : ℕ) ^ 2 by decide, ← pow_mul, ← pow_add, Nat.add_sub_of_le hn.le]

end QCode
