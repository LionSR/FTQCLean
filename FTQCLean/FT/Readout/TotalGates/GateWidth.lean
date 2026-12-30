/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.LocalInverse

/-!
# Marginal cost of one whole layer, control or spare site

For an integer resource cap within bounded distance of the continuous
prediction, replacing it by the next stricter cap costs asymptotically
`(7/3)√k/g` gates below the cube root. This holds at every payload in
the limit. At the cube root the same argument bounds both extremes.
-/

open Filter Real Topology StabCode.Work StabCode.Work.CubicSurplus StabCode.Work.Whole

namespace PauliReadout.Whole

open Cubic
open CeilingGrid Critical

namespace Charge

/-- Difference in minimum budget on tightening the cap by `w`.
For `w = 1` this counts the budgets with optimum exactly `c`. -/
noncomputable def width (b : Charge) (k c : ℕ) (R : ℕ → ℕ → ℕ → ℕ) (w : ℕ) :=
  b.price k (c - w) R - b.price k c R

theorem spread (b : Charge) (z : ℝ) : b.upper z - b.lower z = 18 / 343 * z := by
  cases b <;> simp only [upper, lower] <;> ring

section Finite

variable {b : Charge} {k c d e F : ℕ} {R : ℕ → ℕ → ℕ → ℕ}

theorem Feasible.weaken (hf : b.Feasible k c R e) (hd : c ≤ d) : b.Feasible k d R e := by
  obtain ⟨n, A, T, ht, hu⟩ := hf
  exact ⟨n, A, T, ht, hu.trans hd⟩

theorem price_anti (hf : b.Feasible k c R F) (hd : c ≤ d) :
    b.price k d R ≤ b.price k c R :=
  (price_iff (hf.weaken hd)).mpr (((price_iff hf).mp le_rfl).weaken hd)

/-- Exact budget interval for any two feasible caps. The feasibility
clause discards a zero infimum over an empty set. -/
theorem prices_iff (hf : b.Feasible k c R F) (hd : c ≤ d) :
    e ∈ Set.Ico (b.price k d R) (b.price k c R) ↔
      b.Feasible k d R e ∧ b.cost k e R ∈ Set.Ioc c d := by
  rw [Set.mem_Ico, price_iff (hf.weaken hd), ← not_le, price_iff hf]
  constructor
  · rintro ⟨he, hn⟩
    exact ⟨he, lt_of_not_ge (fun hl => hn (he.optimal.weaken hl)), he.cost_le⟩
  rintro ⟨he, hc, _⟩
  exact ⟨he, fun hl => hc.not_ge hl.cost_le⟩

end Finite

variable (b : Charge) {g : ℕ → ℝ} {z : ℝ} {c : ℕ → ℕ} {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ}
  (h : GateSurplus g) (hz : Tendsto (second g) atTop (𝓝 z))
  (r : ResourceCost R w) (hw : 0 < w) (hc : Near g (fun k => c k / w))

theorem shift_down (c w : ℕ) : (c - w) / w = c / w - 1 := by
  simpa only [mul_one] using Nat.sub_mul_div c w 1

include hc in
theorem near_lower : Near g (fun k => (c k - w) / w) := by
  simp only [shift_down]
  exact hc.pred

include h hz r hw hc

theorem width_bounds :
    Band (fun k => b.width k (c k) R w * slope g k)
      (1 - 18 / 343 * z) (1 + 18 / 343 * z) := by
  have hl := near_lower hc
  have ht := (b.price_bounds h hz r hw hc).sub (b.price_bounds h hz r hw hl)
  have hh := ht.shift (tendsto_const_nhds (x := (1 : ℝ)))
  have he := b.spread z
  rw [show b.lower z - b.upper z + 1 = 1 - 18 / 343 * z by linarith only [he],
    show b.upper z - b.lower z + 1 = 1 + 18 / 343 * z by linarith only [he]] at hh
  apply hh.congr
  filter_upwards [(hc.large h).eventually (eventually_ge_atTop 1),
    b.feasible_quote h hz r hw hl (sub_one_lt (b.lower z))] with k hk hf
  unfold priceError width
  rw [Nat.cast_sub (price_anti hf (Nat.sub_le _ _)), shift_down, Nat.cast_sub hk, Nat.cast_one]
  ring

omit hz in
theorem width_limit (hzero : Tendsto (second g) atTop (𝓝 0)) :
    Tendsto (fun k => b.width k (c k) R w * g k / √(k : ℝ)) atTop (𝓝 (7 / 3)) := by
  have ht := b.width_bounds h hzero r hw hc
  rw [mul_zero, sub_zero, add_zero] at ht
  have hh := (tendsto_order.mpr ht).mul_const (7 / 3)
  rw [one_mul] at hh
  exact hh.congr fun k => by unfold StabCode.Work.Whole.slope; ring

end Charge

end PauliReadout.Whole
