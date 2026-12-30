/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.WholePower
import FTQCLean.FT.Readout.TotalGates.WholeFinite

/-!
# Whole units at and below the cube root

The integer tests certify ranges of budgets at once, including
a pair of distinct exact optima at twice the cube root.
-/

open PauliReadout PauliReadout.Cubic PauliReadout.Whole PauliReadout.Critical
open StabCode.Work StabCode.Work.Whole Symp.Checks.TripartiteLatin
open Filter Real Topology UniformMean

namespace WholeReadoutTests

example : Tendsto (fraction (Match (fun k : ℕ => 2 * (k : ℝ) ^ (3 / 10 : ℝ)))) atTop (𝓝 1) :=
  power_match (by norm_num) (by norm_num) (by norm_num)

example (k : ℕ) :
    roundedCap (fun k : ℕ => 2 * (k : ℝ) ^ (3 / 10 : ℝ)) 0 k =
      ⌈3 * √(k : ℝ) + 7 / 3 - 6 / 7 * (k : ℝ) ^ (1 / 10 : ℝ)⌉₊ := by
  rw [power_cap (by norm_num)]
  norm_num

example :
    Tendsto (avg (fun k : ℕ =>
      (resourceAtGates k (powerGates (3 / 10) 2 k) (fun b a t => 2 * b + 5 * a + 3 * t) : ℝ) / 10 -
        (3 * √(k : ℝ) - 6 / 7 * (k : ℝ) ^ (1 / 10 : ℝ)))) atTop (𝓝 (17 / 6)) := by
  have hh := (power_mean (α := 3 / 10) (c := 2) (by norm_num) (by norm_num) (by norm_num)
    (ResourceCost.weighted 2 5 3) (by decide)).2
  norm_num at hh
  exact hh

example :
    Band (avg (gap (fun k : ℕ => (k : ℝ) ^ (1 / 3 : ℝ))
      (fun _ _ t => t) (fun b a t => max t (max a b)) 1 1)) (27 / 686) (99 / 686) := by
  have r : ResourceCost (fun _ _ t => t) 1 := by simpa using ResourceCost.weighted 0 0 1
  have h := power_surplus (α := 1 / 3) (c := 1) (by norm_num) (by norm_num) (by norm_num)
  simpa using gap_mean h (slow_power (by norm_num) (by norm_num)) cube_limit
    r (by decide) ResourceCost.maximum (by decide)

/-- Certify the whole interval using just natural-number arithmetic. -/
private theorem square {t s l u r : ℕ}
    (hs : s = 3 * t + 1 - r) (hr : 1 ≤ r)
    (hp : unequalPrice (t ^ 2) (t - offset t r) (r - 3 * offset t r) ≤ l)
    (hk : 65536 + 5500 * (r + 1) ≤ t)
    (hu : 3 * (u + 1) + 48 + 9 * (r + 1) + (r + 1) / 132 <
      23 * t + ((56 + 42 * (r + 1)) * t).sqrt) (hle : l ≤ u) :
    Plateau (t ^ 2) s l u := by
  have ht : (t ^ 2).sqrt = t := by rw [sq, Nat.sqrt_eq]
  refine Plateau.of_panel (by rwa [ht]) hr (by rwa [panelPrice, ht]) ⟨by rwa [ht], ?_⟩ hle
  rwa [peakDemand, ht, Nat.sub_self, mul_zero, zero_add]

private theorem common_cap :
    Plateau ((10 ^ 10) ^ 2) 29999999981 76667664552 76667687479 := by
  apply square (t := 10 ^ 10) (r := 20) <;> decide +kernel

example : Match (fun k : ℕ => (k : ℝ) ^ (3 / 10 : ℝ)) ((10 ^ 10) ^ 2) := by
  have hg : (((10 ^ 10) ^ 2 : ℕ) : ℝ) ^ (3 / 10 : ℝ) = 10 ^ 6 := by
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have ht : √(((10 ^ 10) ^ 2 : ℕ) : ℝ) = 10 ^ 10 := by
    rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]
    norm_num
  apply common_cap.match_of_mem
  · rw [roundedCap, center, CubicSurplus.first, ht, hg, Nat.ceil_eq_iff (by decide)]
    norm_num
  · rw [premiumBudget, ht, hg]
    exact ⟨Nat.le_floor (by norm_num), Nat.floor_le_of_le (by norm_num)⟩
  rw [totalBudget, ht, hg]
  exact ⟨Nat.le_floor (by norm_num), Nat.floor_le_of_le (by norm_num)⟩

/-- A cut of 2,133 total gates still attains every optimum. -/
example {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ} (r : ResourceCost R w) :
    resourceAtPremium (10 ^ 20) 76667666666 R = w * 29999999981 ∧
    resourceAtGates (10 ^ 20) 300000000106667664533 R = w * 29999999981 :=
  ⟨common_cap.premium_optimal (by norm_num [Set.mem_Icc]) r,
    common_cap.total_optimal (by norm_num [Set.mem_Icc]) r⟩

example : Plateau ((10 ^ 20) ^ 2) 299999999999999997860
    766666667666544432374 766666667666777765156 := by
  apply square (t := 10 ^ 20) (r := 2141) <;> decide +kernel

/-- At twice the cube root, the total saves exactly one unit. -/
example {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ} (r : ResourceCost R w) :
    resourceAtPremium (10 ^ 36) 7666668666666666666 R = w * 2999999999999142858 ∧
    resourceAtGates (10 ^ 36) 3000000000000000010666668666666666666 R =
      w * 2999999999999142857 := by
  have p : Plateau ((10 ^ 18) ^ 2) 2999999999999142858
      7666668666666307895 7666668666666981939 := by
    apply square (t := 10 ^ 18) (r := 857143) <;> decide +kernel
  have q : Plateau ((10 ^ 18) ^ 2) 2999999999999142857
      7666668666667474556 7666668666668148601 := by
    apply square (t := 10 ^ 18) (r := 857144) <;> decide +kernel
  exact ⟨p.premium_optimal (by norm_num [Set.mem_Icc]) r,
    q.total_optimal (by norm_num [Set.mem_Icc]) r⟩

end WholeReadoutTests
