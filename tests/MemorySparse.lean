/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Single
import FTQCLean.FT.Memory.CheckBudget.GridRun

/-!
# Exact minima with high-rate single-error grids

The minimum ranges over all stabilizer codes in the perfect-syndrome
model. All examples use 10¹² stages and risk 2⁻⁴⁰, with no restriction
on the stage assignment.
-/

open StabCode.Memory

namespace MemorySparseTests

variable {J B : Type*} [Fintype J] [DecidableEq J] [DecidableEq B]

private theorem whole {a n m : ℕ} {d : ℝ} (block : J → B) (hJ : Fintype.card J = 10 ^ 12)
    (ha : 1 < a) (hm : 3 ≤ m) (hn : n = (m + 2) * a) (hc : n ≤ 2 ^ m) (hd : 8 ∣ n)
    (hv : 2 ^ (m + 1) < 1 + 3 * ((m + 1) * a))
    (hp : 1 ≤ d) (hl : 2 * (1 / (2 : ℝ) ^ 40) < (10 : ℝ) ^ 12 * (1 / d))
    (hu : (10 : ℝ) ^ 12 * ((n.choose 2 : ℝ) * (1 / d) ^ 2) ≤ 1 / 2 ^ 40) :
    AtDensity n a block (1 / d) (1 / 2 ^ 40) ∧ minimumBlock a block (1 / d) (1 / 2 ^ 40) = n := by
  have : Nonempty J := Fintype.card_pos_iff.mp (by rw [hJ]; positivity)
  exact exact_density_single block ha hm hn hc hd hv (by positivity)
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      hp |>.trans (by norm_num)) (by norm_num)
    (by simpa only [hJ,Nat.cast_pow,Nat.cast_ofNat] using hl)
    (by simpa only [hJ,Nat.cast_pow,Nat.cast_ofNat] using hu)

theorem per_thousand (block : J → B) (hJ : Fintype.card J = 10 ^ 12) :
    minimumBlock 1000 block (1 / (2 * 10 ^ 16)) (1 / 2 ^ 40) = 16000 := by
  exact
    (whole (a := 1000) (n := 16000) (m := 14) (d := 2 * 10 ^ 16)
    block hJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num [Nat.choose_two_right])).2

theorem per_ten_thousand (block : J → B) (hJ : Fintype.card J = 10 ^ 12) :
    minimumBlock 10000 block (1 / (2 * 10 ^ 17)) (1 / 2 ^ 40) = 200000 := by
  exact
    (whole (a := 10000) (n := 200000) (m := 18) (d := 2 * 10 ^ 17)
    block hJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num [Nat.choose_two_right])).2

theorem per_million (block : J → B) (hJ : Fintype.card J = 10 ^ 12) :
    minimumBlock 1000000 block (1 / (25 * 10 ^ 18)) (1 / 2 ^ 40) = 27000000 := by
  exact
    (whole (a := 1000000) (n := 27000000) (m := 25) (d := 25 * 10 ^ 18)
    block hJ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num [Nat.choose_two_right])).2

/-- A non-dyadic denominator with a larger radius. -/
theorem three_steps (block : J → B) (hJ : Fintype.card J = 10 ^ 12) :
    AtDensity (RateGrid.plan 1000 3) 1000 block (1 / 10 ^ 12) (1 / 2 ^ 40) := by
  have hu : unitSites 1000 = 13000 := by decide
  apply RateGrid.works (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num)
  norm_num [hJ,load,hu]

end MemorySparseTests
