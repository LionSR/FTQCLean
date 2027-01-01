/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Faster
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Saving
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Rates

/-!
# An interval for the optimal price of a shorter deadline

The lower and upper bounds use the same expression
`D = 63(k-t²) + (98+42m)t` when the cap is `3t-m`.
The uncertainty in three times the price is linear in `m`
plus a fourth root of `D`. It is lower order than `√D`
whenever `m = o(t)`.
-/

open Real StabCode.Work

namespace Symp.Checks.TripartiteLatin

/-- Integer interval at cap `3t-m`. -/
structure FastWindow (k m e : ℕ) : Prop where
  lower : 23 * k.sqrt + (fastDemand k m - 1).sqrt + 1 ≤ 3 * e + 58 + 10 * m
  upper : e ≤ batchPrice k k.sqrt (m + 1)

namespace FastWindow

variable {k m e : ℕ}

theorem area (k m : ℕ) :
    batchArea k k.sqrt (m + 1) = fastDemand k m + 21 * (m + 1) ^ 2 + 70 * (m + 1) := by
  have := Nat.sub_add_cancel (Nat.sqrt_le' k)
  unfold batchArea fastDemand
  rw [add_mul, mul_assoc, add_mul m, one_mul, add_mul 98, mul_assoc]
  omega

theorem root (k m : ℕ) :
    (batchArea k k.sqrt (m + 1)).sqrt ≤ (fastDemand k m).sqrt + 10 * (m + 1) := by
  apply Nat.le_of_lt_succ
  apply Nat.sqrt_lt'.mpr
  rw [area]
  nlinarith only [Nat.lt_succ_sqrt' (fastDemand k m), Nat.zero_le m,
    Nat.zero_le (m ^ 2), Nat.zero_le (fastDemand k m).sqrt,
    Nat.zero_le (m * (fastDemand k m).sqrt)]

theorem bid (k m : ℕ) :
    3 * batchPrice k k.sqrt (m + 1) ≤
      23 * k.sqrt + (fastDemand k m).sqrt + 5 * m + 72 * (fastDemand k m).sqrt.sqrt + 392 := by
  have hs : span k.sqrt (m + 1) ≤ fastDemand k m := by
    apply le_trans _ (fastDemand_bounds k m).1
    exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
  have := Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hs)
  have := root k m
  unfold batchPrice
  omega

variable (h : FastWindow k m e)
include h

/-- The price of the explicit circuit is at most this many gates
above the optimum, even against relaxed competitors at the cap. -/
theorem gap :
    batchPrice k k.sqrt (m + 1) ≤ e + 5 * m + 24 * (fastDemand k m).sqrt.sqrt + 150 := by
  have hx : (fastDemand k m).sqrt ≤ (fastDemand k m - 1).sqrt + 1 := by
    have hh : fastDemand k m - 1 < ((fastDemand k m - 1).sqrt + 1) ^ 2 :=
      Nat.lt_succ_sqrt' _
    by_contra! hn
    have ht := Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)
    have := Nat.sqrt_le' (fastDemand k m)
    omega
  have := h.lower
  have := bid k m
  omega

theorem error :
    |correction k e - √(fastDemand k m : ℝ) / 3| ≤
      24 * √√(fastDemand k m : ℝ) + 4 * (m : ℝ) + 131 := by
  let r := (fastDemand k m - 1).sqrt + 1
  have ht : 23 * (k.sqrt : ℝ) + r ≤ 3 * (e : ℝ) + 58 + 10 * m :=
    by exact_mod_cast h.lower
  have hl : fastDemand k m ≤ r ^ 2 := by
    have : fastDemand k m - 1 < r ^ 2 := Nat.lt_succ_sqrt' _
    omega
  have hh : √(fastDemand k m : ℝ) ≤ r :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hl⟩
  have hu : 3 * (e : ℝ) ≤ 23 * (k.sqrt : ℝ) + ((fastDemand k m).sqrt : ℝ) +
      5 * m + 72 * ((fastDemand k m).sqrt.sqrt : ℝ) + 392 := by
    exact_mod_cast (Nat.mul_le_mul_left 3 h.upper).trans (bid k m)
  have hv := Real.nat_sqrt_le_real_sqrt (a := fastDemand k m)
  have hw := (Real.nat_sqrt_le_real_sqrt (a := (fastDemand k m).sqrt)).trans
    (Real.sqrt_le_sqrt hv)
  unfold correction
  rw [abs_le]
  constructor
  · linarith only [ht, hh, Real.real_sqrt_le_nat_sqrt_succ (a := k),
      Real.sqrt_nonneg (√(fastDemand k m : ℝ)), Nat.cast_nonneg (α := ℝ) m]
  linarith only [hu, hw, hv, Real.nat_sqrt_le_real_sqrt (a := k), Nat.cast_nonneg (α := ℝ) m]

end FastWindow

end Symp.Checks.TripartiteLatin
