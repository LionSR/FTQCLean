/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.RefundFinite
import FTQCLean.FT.Readout.TotalGates.RefundPower

/-!
# Certified gate cuts, upgrade costs and cumulative savings

The finite tests bound the true optima for every admissible
cost with positive weight, allowing new circuits at each price.
-/

open Filter Real Finset Topology StabCode.Work Symp.Checks.TripartiteLatin
open PauliReadout PauliReadout.Whole PauliReadout.Whole.Charge PauliReadout.Critical

namespace GateRefundTests

noncomputable def g (k : ℕ) := (k : ℝ) ^ (3 / 10 : ℝ)

variable {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ} (r : ResourceCost R w) (hw : 0 < w)

example :
    Tendsto (fun n => (∑ k ∈ range n, (Charge.total.refund g
      (fun b a t => max t (max a b)) k : ℝ)) / (n : ℝ) ^ (6 / 5 : ℝ))
      atTop (𝓝 (35 / 36)) := by
  have h := (Charge.total.power_sum (α := 3 / 10) (c := 1) (by norm_num) (by norm_num)
    (by norm_num) ResourceCost.maximum (by decide)).1
  norm_num at h
  exact h

example :
    Tendsto (fraction (fun k => 7 / 6 * (k : ℝ) ^ (1 / 5 : ℝ) ≤
      Charge.premium.refund g (fun b a t => 2 * b + 5 * a + 3 * t) k)) atTop (𝓝 (1 / 2)) := by
  have h := (Charge.premium.power_frequency (α := 3 / 10) (c := 1) (by norm_num)
    (by norm_num) (by norm_num) (ResourceCost.weighted 2 5 3) (by decide) (7 / 6)).1
  norm_num [CeilingGrid.clip, min_def, max_def] at h
  exact h

include r hw in
example (b : Charge) :
    Tendsto (fun k => ((b.refund g R k : ℝ) + b.upgrade g R w k) / (k : ℝ) ^ (1 / 5 : ℝ))
      atTop (𝓝 (7 / 3)) := by
  have h := b.power_step (α := 3 / 10) (c := 1) (by norm_num) (by norm_num) (by norm_num) r hw
  norm_num at h
  exact h

private theorem square {t s l u a : ℕ}
    (hs : s = 3 * t + 1 - a) (ha : 1 ≤ a) (hk : 65536 + 5500 * a ≤ t) (hl : 0 < l)
    (hu : unequalPrice (t ^ 2) (t - offset t a) (a - 3 * offset t a) ≤ u)
    (hx : 7 * a ^ 2 + (3 * (l - 1) + 40 + 9 * a + shiftCost t a - 23 * t) ^ 2 <
      (56 + 42 * a) * t) :
    PriceRange .premium (t ^ 2) s l u ∧
      PriceRange .total (t ^ 2) s (3 * t ^ 2 + s + l) (3 * t ^ 2 + s + u) := by
  have ht : (t ^ 2).sqrt = t := by rw [sq, Nat.sqrt_eq]
  apply PriceRange.of_panel (ρ := a) (by rwa [ht]) ha (by rwa [ht]) hl
  · rwa [panelPrice, ht]
  rwa [peakDemand, ht, Nat.sub_self, mul_zero, zero_add]

include r hw

/-- At a trillion payload qubits use a surcharge of 4,800 gates. -/
example :
    let p := fun _ : ℕ => (4800 : ℝ)
    Charge.total.optimum p R (10 ^ 12) = w * 2999998 ∧
    Charge.total.refund p R (10 ^ 12) ∈ Set.Icc 213 329 ∧
    Charge.total.upgrade p R w (10 ^ 12) ∈ Set.Icc 159 274 := by
  intro p
  have hp := square (t := 10 ^ 6) (s := 2999998) (l := 7671139) (u := 7671255) (a := 3)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have hq := square (t := 10 ^ 6) (s := 2999997) (l := 7671628) (u := 7671743) (a := 4)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have he : Charge.total.budget p ((10 ^ 6) ^ 2) = 3000010671466 := by
    simp only [budget, base, p, Nat.cast_pow]
    rw [Real.sqrt_sq (by positivity), Nat.floor_eq_iff (by positivity)]
    norm_num
  have hh := (hp.2.bounds (g := p) r hw hq.2 (by decide) (by rw [he]; norm_num [Set.mem_Ico])).2
  rw [he] at hh
  exact hh

/-- The same two price certificates yield simultaneous bounds for
the premium and total optima at `g = k^(3/10)`. -/
example :
    Charge.premium.refund g R (10 ^ 20) ∈ Set.Icc 2114 2300 ∧
    Charge.premium.upgrade g R w (10 ^ 20) ∈ Set.Icc 20815 21002 ∧
    Charge.total.refund g R (10 ^ 20) ∈ Set.Icc 2133 2319 ∧
    Charge.total.upgrade g R w (10 ^ 20) ∈ Set.Icc 20795 20982 := by
  have hp := square (t := 10 ^ 10) (s := 29999999981) (l := 76667664366) (u := 76667664552)
    (a := 20) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have hq := square (t := 10 ^ 10) (s := 29999999980) (l := 76667687481) (u := 76667687668)
    (a := 21) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have hg : g ((10 ^ 10) ^ 2) = 10 ^ 6 := by
    rw [g, Nat.cast_pow, Nat.cast_pow, ← pow_mul, ← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have he : Charge.premium.budget g ((10 ^ 10) ^ 2) = 76667666666 := by
    simp only [budget, base, hg, Nat.cast_pow]
    rw [Real.sqrt_sq (by positivity), Nat.floor_eq_iff (by positivity)]
    norm_num
  have ht : Charge.total.budget g ((10 ^ 10) ^ 2) = 300000000106667666666 := by
    simp only [budget, base, hg, Nat.cast_pow]
    rw [Real.sqrt_sq (by positivity), Nat.floor_eq_iff (by positivity)]
    norm_num
  have h₁ := (hp.1.bounds (g := g) r hw hq.1 (by decide) (by rw [he]; norm_num [Set.mem_Ico])).2.2
  have h₂ := (hp.2.bounds (g := g) r hw hq.2 (by decide) (by rw [ht]; norm_num [Set.mem_Ico])).2.2
  rw [he] at h₁
  rw [ht] at h₂
  exact ⟨h₁.1, h₁.2, h₂⟩

end GateRefundTests
