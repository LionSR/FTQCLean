/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Repriced

/-!
# Savings from dropping batches

Increasing the offset by one removes three batches and restores
two board lines. The peak stays fixed. In three times the gate
premium this saves at least eight units before the last division
by three. Both nonlinear terms of the budget can only decrease.
-/

open StabCode.Work

namespace Symp.Checks.TripartiteLatin

/-- Effective width after the change of board. -/
def reducedSpan (t ρ : ℕ) :=
  let j := offset t ρ
  span (t - j) (ρ - 3 * j)

variable {k ρ : ℕ}

namespace Offset

theorem reducedSpan_le (hρ : 1 ≤ ρ) (ht : 65536 + 5500 * ρ ≤ k.sqrt) :
    reducedSpan k.sqrt ρ ≤ span k.sqrt ρ :=
  (choose hρ ht).span_le

/-- A pointwise comparison with the unreduced gate budget. -/
theorem improves (hρ : 1 ≤ ρ) (ht : 65536 + 5500 * ρ ≤ k.sqrt) :
    reducedPrice k ρ + 8 * offset k.sqrt ρ / 3 ≤ finePrice k k.sqrt ρ := by
  have h := choose hρ ht
  have := Nat.sqrt_le_sqrt h.smaller
  have := Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt h.span_le))
  have := h.batches
  have := h.board
  simp only [reducedPrice, finePrice]
  omega

theorem strict (hρ : 4 ≤ ρ) (ht : 65536 + 5500 * ρ ≤ k.sqrt) :
    reducedPrice k ρ + 2 ≤ finePrice k k.sqrt ρ := by
  have := improves (by omega : 1 ≤ ρ) ht
  have := small ht
  unfold offset at *
  omega

theorem demand_root (ht : 65536 + 5500 * ρ ≤ k.sqrt) :
    480 * ρ ≤ (peakDemand k ρ).sqrt := by
  apply Nat.le_sqrt'.mpr
  unfold peakDemand
  nlinarith only [Nat.mul_le_mul_right ρ ht, Nat.zero_le (k - k.sqrt ^ 2),
    Nat.zero_le k.sqrt, Nat.zero_le (ρ ^ 2), Nat.zero_le ρ]

theorem bid (hρ : 1 ≤ ρ) (ht : 65536 + 5500 * ρ ≤ k.sqrt) :
    3 * reducedPrice k ρ + 8 * offset k.sqrt ρ + 5 * ρ ≤
      23 * k.sqrt + (peakDemand k ρ).sqrt + 60 * (reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt + 185 := by
  have h := choose hρ ht
  have hh : (batchArea k (k.sqrt - offset k.sqrt ρ) (ρ - 3 * offset k.sqrt ρ)).sqrt ≤
      (peakDemand k ρ).sqrt + 1 := by
    apply Nat.le_of_lt_succ
    apply Nat.sqrt_lt'.mpr
    nlinarith only [h.near_demand, Nat.lt_succ_sqrt' (peakDemand k ρ), demand_root ht,
      Nat.zero_le ρ]
  have := h.batches
  have := h.board
  simp only [reducedPrice, finePrice, reducedSpan]
  omega

/-- The linear deduction is now `(51/7)ρ` in three times the
price, up to rounding and a term of order `ρ²/⌊√k⌋`. -/
theorem price (hρ : 1 ≤ ρ) (ht : 65536 + 5500 * ρ ≤ k.sqrt) :
    21 * reducedPrice k ρ + 51 * ρ ≤ 161 * k.sqrt + 7 * (peakDemand k ρ).sqrt +
      420 * (reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt + 1351 + 8 * (2 * ρ ^ 2 / k.sqrt) := by
  have h := choose hρ ht
  have := h.batches
  have := h.near
  have := bid hρ ht
  omega

end Offset

end Symp.Checks.TripartiteLatin
