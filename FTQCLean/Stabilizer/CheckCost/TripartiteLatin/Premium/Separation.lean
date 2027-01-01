/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Budget
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Cap

/-!
# Separation of two consecutive resource budgets

At the tighter budget the squared upper and lower terms
differ by at most `8t/15` before rounding. Removing just
one resource unit raises the lower term squared by `42t`.
This gap absorbs all the costs of the two residual panels.
-/

open StabCode.Work

namespace Symp.Checks.TripartiteLatin

variable {k b : ℕ}

/-- Above the change of constraint, the excess in the
squared price is bounded by `(y² - 2b)²/y²`. -/
private theorem square_gap {y q v : ℕ} (hb : 65536 ≤ b) (hy : 3 * y ^ 2 ≤ q)
    (hu : q ≤ 10 * b) (hl : 6 * b < 3 * (y + 1) ^ 2)
    (hv : v + 28 * b = 21 * q) :
    15 * (8 * y - 2 * b / y - 1) ^ 2 ≤ 15 * v + 8 * b := by
  have ht : 100 ≤ y := by
    by_contra! hh
    nlinarith only [hb, hl, Nat.pow_le_pow_left hh.le 2, hh]
  have h₁ : 6 * b ≤ 5 * y ^ 2 := by nlinarith only [hl, ht]
  have h₂ := hy.trans hu
  have h₃ : 15 * y ^ 4 + 60 * b ^ 2 ≤ 68 * y ^ 2 * b := by
    have ha : 0 ≤ 5 * (y : ℤ) ^ 2 - 6 * b := sub_nonneg.mpr (by exact_mod_cast h₁)
    have hc : 0 ≤ 10 * (b : ℤ) - 3 * y ^ 2 := sub_nonneg.mpr (by exact_mod_cast h₂)
    nlinarith only [mul_nonneg ha hc]
  have hp : 0 < y := by omega
  have he : y * (8 * y - 2 * b / y - 1) + 2 * b ≤ 8 * y ^ 2 := by
    have hm := Nat.div_add_mod (2 * b) y
    have hr := Nat.mod_lt (2 * b) hp
    have hi : 2 * b / y + 1 ≤ 8 * y := by
      apply Nat.le_of_mul_le_mul_left _ hp
      nlinarith only [hm, hr, ht, h₁, Nat.zero_le (2 * b % y)]
    have hh : 8 * y - 2 * b / y - 1 + 1 + 2 * b / y = 8 * y := by omega
    nlinarith only [hm, hr, congrArg (y * ·) hh]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hp 2)
  have hw : y * (8 * y - 2 * b / y - 1) ≤ 8 * y ^ 2 - 2 * b := by omega
  have hh := Nat.sub_add_cancel (show 2 * b ≤ 8 * y ^ 2 by omega)
  linarith only [h₃, Nat.pow_le_pow_left hw 2, congrArg (· ^ 2) hh,
    congrArg (fun x => x * b) hh, congrArg (fun x => x * y ^ 2) hv, Nat.mul_le_mul_right (y ^ 2) hy]

theorem demand_eq (k : ℕ) :
    capDemand k 1 = 7 * area k k.sqrt ∧ capDemand k 0 = capDemand k 1 + 42 * k.sqrt := by
  have := Nat.sqrt_le' k
  unfold capDemand area
  norm_num
  omega

/-- In the first third of each interval the two expressions
agree before taking integer roots. -/
theorem tariff_eq (hq : 3 * k ≤ 3 * k.sqrt ^ 2 + 2 * k.sqrt) :
    tariff k k.sqrt = (capDemand k 1).sqrt := by
  rw [tariff, ite_eq_left (by unfold quota; omega), (demand_eq k).1]

theorem tariff_close (hk : 65536 ≤ k.sqrt) :
    15 * (tariff k k.sqrt - 1) ^ 2 ≤ 15 * capDemand k 1 + 8 * k.sqrt := by
  by_cases hq : 3 * k ≤ 3 * k.sqrt ^ 2 + 2 * k.sqrt
  · rw [tariff_eq hq]
    have := (Nat.pow_le_pow_left (Nat.sub_le (capDemand k 1).sqrt 1) 2).trans
      (Nat.sqrt_le' (capDemand k 1))
    omega
  have hh : 6 * k.sqrt < quota k k.sqrt := by unfold quota; omega
  rw [tariff, ite_eq_right (not_le.mpr hh)]
  obtain ⟨_, hf, hu⟩ := (exact_range hk).eqns
  let y := (quota k k.sqrt / 3).sqrt
  have h₁ : y ^ 2 ≤ quota k k.sqrt / 3 := Nat.sqrt_le' _
  have h₂ : quota k k.sqrt / 3 < (y + 1) ^ 2 := Nat.lt_succ_sqrt' _
  apply square_gap (y := y) (q := quota k k.sqrt) hk (by omega) hu (by omega)
  rw [(demand_eq k).1]
  omega

/-- There is room for a fourth-root increase over the main
panel charge before the price of one fewer layer is reached. -/
theorem separation (hk : 65536 ≤ k.sqrt) :
    (5 * (tariff k k.sqrt - 1) + 7 * k.sqrt.sqrt) ^ 2 < 25 * capDemand k 0 := by
  have hu : tariff k k.sqrt - 1 ≤ 14 * k.sqrt.sqrt :=
    (Nat.sub_le _ _).trans (exact_range hk).tariff_bound
  nlinarith only [tariff_close hk, (demand_eq k).2, Nat.sqrt_le' k.sqrt, hk,
    Nat.mul_le_mul_right k.sqrt.sqrt hu]

/-- Uniform comparison after including every rounding term.
The threshold here is `60^8` logical qubits. -/
theorem tight_separation (hp : 60 ≤ k.sqrt.sqrt.sqrt) :
    3 * tight k + 320 < 23 * k.sqrt + (capDemand k 0 - 1).sqrt + 1 := by
  have hu : 3600 ≤ k.sqrt.sqrt := Nat.le_sqrt.mp hp
  have hk : 65536 ≤ k.sqrt := by
    have hm : 256 ≤ k.sqrt.sqrt := by omega
    exact Nat.le_sqrt.mp hm
  have hv : 360 * k.sqrt.sqrt.sqrt + 3540 ≤ 7 * k.sqrt.sqrt := by
    nlinarith only [Nat.sqrt_le' k.sqrt.sqrt, hp, Nat.mul_le_mul_left k.sqrt.sqrt.sqrt hp]
  have he : (tariff k k.sqrt + 72 * k.sqrt.sqrt.sqrt + 707) ^ 2 < capDemand k 0 := by
    have hq : 5 * (tariff k k.sqrt + 72 * k.sqrt.sqrt.sqrt + 707) ≤
        5 * (tariff k k.sqrt - 1) + 7 * k.sqrt.sqrt := by
      have sub (a : ℕ) : a ≤ (a - 1) + 1 := by omega
      linarith only [hv, sub (tariff k k.sqrt)]
    nlinarith only [Nat.pow_le_pow_left hq 2, separation hk]
  have hr : tariff k k.sqrt + 72 * k.sqrt.sqrt.sqrt + 707 ≤ (capDemand k 0 - 1).sqrt :=
    Nat.le_sqrt'.mpr (by omega)
  unfold tight price
  omega

end Symp.Checks.TripartiteLatin
