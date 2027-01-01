/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Mean
import FTQCLean.FT.Readout.TotalGates.ThreeSavings
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Square

/-!
# Whole-unit savings at coefficient five

Exact optima across a single square interval. At the square
the fourth unit has limiting frequency only `1/126`. A panel
chosen for this payload gives it with nine premium gates left.
-/

open PauliReadout PauliReadout.Critical Symp.Checks.TripartiteLatin StabCode.Work
open Filter Real Topology

namespace CriticalReadoutTests

example : Tendsto (fraction (ExactSaving 5 4)) atTop (𝓝 (1 / 126)) := by
  convert ExactSaving.density (c := 5) (ρ := 4) (by norm_num) (by decide) using 1
  norm_num [mass, share, balance]

example : Tendsto (average (gateSaving 5 (fun b a t => max t (max a b)) 1))
    atTop (𝓝 (85 / 42)) := by
  convert (gate_savings 5 ResourceCost.maximum (by decide)).average_limit (by norm_num) using 1
  norm_num [meanSaving]

example : Tendsto (average (premiumSaving 5 (fun b a t => 2 * b + 5 * a + 3 * t) 10))
    atTop (𝓝 (85 / 42)) := by
  convert (premium_savings 5 (ResourceCost.weighted 2 5 3) (by decide)).average_limit
    (by norm_num) using 1
  norm_num [meanSaving]

private theorem root : √(1000000 : ℝ) = 1000 := by
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  norm_num

private theorem certificate {k b a e ρ : ℕ} (h : BatchDesign k b a e)
    (hk : k.sqrt = 1000000) (hρ : 1 ≤ ρ) (hr : ρ ≤ 4)
    (hs : 3 * b + 2 * a + 1 = 3000001 - ρ) (he : e ≤ 7671666)
    (hu : 15160 ^ 2 < peakDemand k (ρ + 1)) : ExactSaving 5 ρ k := by
  have ha : cap ρ k = 3 * b + 2 * a + 1 := by unfold cap; omega
  apply ExactSaving.of_price (e := e) (by norm_num) hρ (by omega)
  · rw [ha]
    exact .of_latin_batches h le_rfl (by omega)
  · rw [hk]
    norm_num [root]
    linarith only [show (e : ℝ) ≤ 7671666 by exact_mod_cast he]
  rw [hk]
  apply lt_of_le_of_lt _ (show (15160 : ℝ) ^ 2 < peakDemand k (ρ + 1) by exact_mod_cast hu)
  apply pow_le_pow_left₀ (by positivity)
  norm_num [root]
  linarith only [show (ρ : ℝ) ≤ 4 by exact_mod_cast hr]

/-- The general formula is 77 gates above the budget. -/
example : panelPrice 1000000000000 4 = 7671743 := by
  unfold panelPrice unequalPrice
  rw [show Nat.sqrt 1000000000000 = 1000000 from Nat.sqrt_eq 1000000]
  decide +kernel

theorem fourth_panel : BatchDesign 1000000000000 999998 1 7671657 := by
  have m := Component.unequal (l := 1022) (r := 1088) (a := 737) (q := 667018)
    (by decide) (by decide) (by decide)
  have s := Component.one (x := 2) (y := 5) (by decide) (by decide)
  apply (m.add s).batches (w := 334036) <;> decide

theorem four : ExactSaving 5 4 1000000000000 := by
  apply certificate fourth_panel (Nat.sqrt_eq 1000000) <;> decide +kernel

example : Direct 1000002999997 1000000000000 2999997 3000010671654 2999997 :=
  .of_latin_batches fourth_panel (by decide) (by decide)

private theorem prices :
    powerBudget (1 / 4) 5 1000000000000 = 7671666 ∧
    powerGates (1 / 4) 5 1000000000000 = 3000010671666 := by
  have hs : √(1000000000000 : ℝ) = 1000000 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  have hr : (1000000000000 : ℝ) ^ (1 / 4 : ℝ) = 1000 := by
    rw [← root, ← hs, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity)]
    norm_num
  unfold powerBudget powerGates
  push_cast
  rw [hs, hr, Nat.floor_eq_iff (by positivity), Nat.floor_eq_iff (by positivity)]
  norm_num

/-- Each axis separately, all three together and every weighting. -/
theorem four_exact {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ} (h : ResourceCost R w) :
    resourceAtPremium 1000000000000 7671666 R = w * 2999997 ∧
    resourceAtGates 1000000000000 3000010671666 R = w * 2999997 := by
  have hh := four.optimal h
  rw [prices.1, prices.2, cap,
    show Nat.sqrt 1000000000000 = 1000000 from Nat.sqrt_eq 1000000] at hh
  exact hh

theorem three : ExactSaving 5 3 1000000333333 := by
  have m := Component.unequal (l := 983) (r := 1065) (a := 669) (q := 250344)
    (by decide) (by decide) (by decide)
  have s := Component.one (x := 2) (y := 2) (by decide) (by decide)
  have h : BatchDesign 1000000333333 999997 3 7671416 := by
    apply (m.add s).batches (w := 334015) <;> decide
  apply certificate h <;> decide +kernel

theorem two : ExactSaving 5 2 1000001000000 := by
  have m := Component.unequal (l := 985) (r := 1011) (a := 712) (q := 416998)
    (by decide) (by decide) (by decide)
  have s := Component.one (x := 2) (y := 3) (by decide) (by decide)
  have u := Component.square (q := 2) (by decide)
  have h : BatchDesign 1000001000000 999998 2 7671425 := by
    apply (m.add (s.add (u.add u))).batches (w := 333998) <;> decide
  apply certificate h <;> decide +kernel

theorem one : ExactSaving 5 1 1000001666666 := by
  have m := Component.unequal (l := 1010) (r := 1042) (a := 665) (q := 583674)
    (by decide) (by decide) (by decide)
  have s := Component.one (x := 2) (y := 2) (by decide) (by decide)
  have u := Component.square (q := 2) (by decide)
  have h : BatchDesign 1000001666666 999999 1 7671421 := by
    apply (m.add (s.add u)).batches (w := 334017) <;> decide
  apply certificate h <;> decide +kernel

end CriticalReadoutTests
