/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.Price
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Separation

/-!
# Exact resource threshold at the tight circuit's total cost

The squared separation between successive layer budgets absorbs
a shift of `36/25` fourth roots in three times the price. This
covers rounding and the extra gate available at a shorter length
once `k ≥ 56^8`.
-/

open Symp.Checks.TripartiteLatin

namespace StabCode.Work

variable {k n G U : ℕ}

/-- Total number of gates in the tight construction. -/
def tightGates (k : ℕ) := 3 * k + (3 * k.sqrt + 1 + tight k)

private theorem strong_separation (hk : 65536 ≤ k.sqrt) :
    (25 * (tariff k k.sqrt - 1) + 36 * k.sqrt.sqrt) ^ 2 < 625 * capDemand k 0 := by
  have hq : 256 ≤ k.sqrt.sqrt := Nat.le_sqrt.mpr hk
  have hd : capDemand k 1 ≤ 182 * k.sqrt := by
    rw [show capDemand k 1 = peakDemand k 0 by simp [peakDemand, capDemand]]
    exact peakDemand_upper _ _
  have hw : 8 * (tariff k k.sqrt - 1) ≤ 109 * k.sqrt.sqrt := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    nlinarith only [hd, tariff_close hk, Nat.lt_succ_sqrt' k.sqrt, hq,
      Nat.mul_le_mul_left k.sqrt.sqrt hq]
  nlinarith only [tariff_close hk, (demand_eq k).2, Nat.sqrt_le' k.sqrt, hk,
    Nat.mul_le_mul_right k.sqrt.sqrt hw]

theorem total_separation (hp : 56 ≤ k.sqrt.sqrt.sqrt) :
    3 * tight k + 61 < 23 * k.sqrt + (peakDemand k 1 - 1).sqrt + 1 := by
  have hq : 3136 ≤ k.sqrt.sqrt := Nat.le_sqrt.mp hp
  have ht : 9834496 ≤ k.sqrt := Nat.le_sqrt.mp hq
  have hu : 25 * (72 * k.sqrt.sqrt.sqrt + 449) ≤ 36 * k.sqrt.sqrt := by
    nlinarith only [Nat.sqrt_le' k.sqrt.sqrt, hp, Nat.mul_le_mul_left k.sqrt.sqrt.sqrt hp]
  have he : (tariff k k.sqrt + 72 * k.sqrt.sqrt.sqrt + 448) ^ 2 < capDemand k 0 := by
    have hb : 25 * (tariff k k.sqrt + 72 * k.sqrt.sqrt.sqrt + 448) ≤
        25 * (tariff k k.sqrt - 1) + 36 * k.sqrt.sqrt := by
      have sub (x : ℕ) : x ≤ x - 1 + 1 := by omega
      linarith only [hu, sub (tariff k k.sqrt)]
    nlinarith only [Nat.pow_le_pow_left hb 2,
      strong_separation ((by decide : 65536 ≤ 9834496).trans ht)]
  rw [show peakDemand k 1 = capDemand k 0 by simp [peakDemand, capDemand]]
  have hr : tariff k k.sqrt + 72 * k.sqrt.sqrt.sqrt + 448 ≤ (capDemand k 0 - 1).sqrt :=
    Nat.le_sqrt'.mpr (by omega)
  unfold tight price
  omega

theorem PeakWork.tight_peak (h : PeakWork k G U) (hg : G ≤ tightGates k)
    (hp : 56 ≤ k.sqrt.sqrt.sqrt) : 3 * k.sqrt + 1 ≤ U := by
  have hq : 3136 ≤ k.sqrt.sqrt := Nat.le_sqrt.mp hp
  have ht : 9834496 ≤ k.sqrt := Nat.le_sqrt.mp hq
  by_contra! hn
  have := h.total_peak_price (ρ := 1) (by omega) (by omega)
  have := total_separation hp
  unfold tightGates at hg
  omega

/-- Every competitor at the same total gate count needs at
least the length of the tight circuit. -/
theorem tight_length (h : Work n k 3 G) (hg : G ≤ tightGates k)
    (hp : 56 ≤ k.sqrt.sqrt.sqrt) : k + (3 * k.sqrt + 1) ≤ n := by
  have := h.peak_work.tight_peak hg hp
  omega

end StabCode.Work
