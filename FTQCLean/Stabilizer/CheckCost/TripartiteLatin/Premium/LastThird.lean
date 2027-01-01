/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Window

/-!
# Sharp premium at the upper end of the interval

When `3k ≥ 3t² + 4t`, take three batches at the next width.
The clock no longer has to pay for the excess of internal
triangles on the original square. This also fixes the upper
envelope for the whole interval between consecutive squares.
-/

open Real StabCode.Work

namespace Symp.Checks.TripartiteLatin.Window

variable {k e : ℕ}

private theorem area_le (hk : 262144 ≤ k.sqrt) :
    (batchArea k (k.sqrt + 1) 3).sqrt ≤ (capDemand k 1).sqrt + 1 := by
  have hd : batchArea k (k.sqrt + 1) 3 = capDemand k 1 + 518 := by
    have := Nat.sub_add_cancel (Nat.sqrt_le' k)
    unfold batchArea capDemand
    rw [add_sq]
    norm_num
    omega
  have hl : 260 ≤ (capDemand k 1).sqrt := Nat.le_sqrt'.mpr (by unfold capDemand; norm_num; omega)
  apply Nat.le_of_lt_succ
  apply Nat.sqrt_lt'.mpr
  rw [hd]
  nlinarith only [hl, Nat.lt_succ_sqrt' (capDemand k 1)]

private theorem span_le (t : ℕ) : (span (t + 1) 3).sqrt.sqrt ≤ 2 * t.sqrt.sqrt + 1 := by
  have hh : (span (t + 1) 3).sqrt < 4 * (t.sqrt + 1) := by
    apply Nat.sqrt_lt'.mpr
    have he : span (t + 1) 3 ≤ 10 * t := by unfold span; omega
    nlinarith only [he, Nat.lt_succ_sqrt' t, Nat.zero_le t]
  apply Nat.le_of_lt_succ
  apply Nat.sqrt_lt'.mpr
  nlinarith only [hh, Nat.lt_succ_sqrt' t.sqrt]

variable (h : Window k e)
include h

theorem last (hk : 262144 ≤ k.sqrt) (hq : 3 * k.sqrt ^ 2 + 4 * k.sqrt ≤ 3 * k) :
    3 * e ≤ 23 * k.sqrt + (capDemand k 1).sqrt + 144 * k.sqrt.sqrt.sqrt + 468 := by
  have ha := area_le hk
  have hs := span_le k.sqrt
  have hu := h.next_width hk hq
  unfold batchPrice at hu
  omega

theorem uniform (hk : 262144 ≤ k.sqrt) :
    3 * e ≤ 23 * k.sqrt + (182 * k.sqrt).sqrt + 144 * k.sqrt.sqrt.sqrt + 468 := by
  by_cases hq : 3 * k.sqrt ^ 2 + 4 * k.sqrt ≤ 3 * k
  · have hu : capDemand k 1 ≤ 182 * k.sqrt := by
      have hx : k < (k.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' k
      rw [add_sq] at hx
      unfold capDemand
      norm_num at hx ⊢
      omega
    have := Nat.sqrt_le_sqrt hu
    have := h.last hk hq
    omega
  have hs := (exact_range (by omega : 65536 ≤ k.sqrt)).near_tariff
    (by unfold quota; omega)
  have hl : 12 * k.sqrt.sqrt ≤ (182 * k.sqrt).sqrt :=
    Nat.le_sqrt'.mpr (by nlinarith only [Nat.sqrt_le' k.sqrt, Nat.zero_le k.sqrt])
  have hu := h.upper
  unfold tight price at hu
  omega

theorem worst (hk : 262144 ≤ k.sqrt) :
    correction k e ≤ √182 / 3 * √√(k : ℝ) + 48 * √√√(k : ℝ) + 156 := by
  have hu : 3 * (e : ℝ) ≤ 23 * (k.sqrt : ℝ) + ((182 * k.sqrt).sqrt : ℝ) +
      144 * (k.sqrt.sqrt.sqrt : ℝ) + 468 := by exact_mod_cast h.uniform hk
  have hl := Real.nat_sqrt_le_real_sqrt (a := k)
  have hv := (Real.nat_sqrt_le_real_sqrt (a := k.sqrt)).trans (Real.sqrt_le_sqrt hl)
  have hw := (Real.nat_sqrt_le_real_sqrt (a := k.sqrt.sqrt)).trans (Real.sqrt_le_sqrt hv)
  have hh := Real.nat_sqrt_le_real_sqrt (a := 182 * k.sqrt)
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 182)] at hh
  unfold correction
  linarith only [hu, hl, hw, hh, mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hl)
    (Real.sqrt_nonneg 182)]

end Symp.Checks.TripartiteLatin.Window
