/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.RefundLaw
import FTQCLean.FT.Readout.TotalGates.WholeMean

/-!
# Mean gate savings

Below the cube root the removable number of gates, multiplied
by `g/√k`, has mean tending to `7/6`. The same holds for the
additional gate budget needed to save one more resource unit.
At the cube root we bound both means.
-/

open Filter Real Topology StabCode.Work StabCode.Work.CubicSurplus StabCode.Work.Whole

namespace PauliReadout.Whole

open Cubic
open CeilingGrid Critical

namespace Charge

open UniformMean Finset

private theorem mean_bound {f : ℕ → ℝ} {l u : ℝ} (hf : Band f l u) : Band (avg f) l u := by
  constructor
  · intro a ha
    obtain ⟨x, hx, hx'⟩ := exists_between ha
    exact UniformMean.lower ((hf.1 x hx').mono fun _ h => h.le)
      (tendsto_const_nhds (x := x)).cesaro hx
  intro a ha
  obtain ⟨x, hx, hx'⟩ := exists_between ha
  exact UniformMean.upper ((hf.2 x hx).mono fun _ h => h.le)
    (tendsto_const_nhds (x := x)).cesaro hx'

variable (b : Charge) {g : ℕ → ℝ} {z : ℝ} {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ}
  (h : GateSurplus g) (hz : Tendsto (second g) atTop (𝓝 z))
  (r : ResourceCost R w) (hw : 0 < w)
  (hs : Slow (first g))

include h hs

private theorem mean_of_error {f j : ℕ → ℝ}
    (hp : Measured g f (b.lower z) (b.upper z))
    (he : Band (fun k => j k - deviation g f k) (b.lower z) (b.upper z)) :
    Band (avg j) (1 / 2 - 18 / 343 * z) (1 / 2 + 18 / 343 * z) := by
  have hx : Band (fun k => deviation g f k - j k) (-b.upper z) (-b.lower z) := by
    constructor
    · intro a ha
      filter_upwards [he.2 (-a) (by linarith)] with k hk
      linarith only [hk]
    intro a ha
    filter_upwards [he.1 (-a) (by linarith)] with k hk
    linarith only [hk]
  have hh := (hp.mean h hs).sub (mean_bound hx)
  rw [show 1 / 2 - b.upper z - -b.lower z = 1 / 2 - 18 / 343 * z by linarith [b.spread z],
    show 1 / 2 - b.lower z - -b.upper z = 1 / 2 + 18 / 343 * z by linarith [b.spread z]] at hh
  apply hh.congr
  filter_upwards with n
  simp only [avg, sum_sub_distrib, mul_sub, sub_sub_cancel]

include hz r hw

theorem refund_mean :
    Band (avg (scaled g (b.refund g R))) (1 / 2 - 18 / 343 * z) (1 / 2 + 18 / 343 * z) :=
  b.mean_of_error h hs (b.measured r hw h hz) (b.refund_error h hz r hw)

theorem upgrade_mean :
    Band (avg (scaled g (b.upgrade g R w))) (1 / 2 - 18 / 343 * z) (1 / 2 + 18 / 343 * z) := by
  have ht := b.mean_of_error h hs (b.measured r hw h hz) (b.upgrade_error h hz r hw)
  have h₁ : Band (avg (fun _ : ℕ => (1 : ℝ))) 1 1 := tendsto_order.mp tendsto_const_nhds.cesaro
  have hh := h₁.sub ht
  rw [show 1 - (1 / 2 + 18 / 343 * z) = 1 / 2 - 18 / 343 * z by ring,
    show 1 - (1 / 2 - 18 / 343 * z) = 1 / 2 + 18 / 343 * z by ring] at hh
  apply hh.congr
  filter_upwards with n
  simp only [avg, sum_sub_distrib, mul_sub, sub_sub_cancel]

omit h hz r hw hs in
private theorem unscale {d : ℕ → ℕ}
    (hd : Band (avg (scaled g d)) (1 / 2 - 18 / 343 * 0) (1 / 2 + 18 / 343 * 0)) :
    Tendsto (avg (fun k => d k * g k / √(k : ℝ))) atTop (𝓝 (7 / 6)) := by
  rw [mul_zero, sub_zero, add_zero] at hd
  have ht := (tendsto_order.mpr hd).mul_const (7 / 3)
  rw [show 1 / 2 * (7 / 3 : ℝ) = 7 / 6 by norm_num] at ht
  apply ht.congr
  intro n
  rw [avg, avg, mul_assoc, sum_mul]
  congr 1
  apply sum_congr rfl
  intro k _
  unfold scaled StabCode.Work.Whole.slope
  ring

omit hz in
theorem mean_limits (hzero : Tendsto (second g) atTop (𝓝 0)) :
    Tendsto (avg (fun k => b.refund g R k * g k / √(k : ℝ))) atTop (𝓝 (7 / 6)) ∧
    Tendsto (avg (fun k => b.upgrade g R w k * g k / √(k : ℝ))) atTop (𝓝 (7 / 6)) :=
  ⟨unscale (b.refund_mean h hzero r hw hs), unscale (b.upgrade_mean h hzero r hw hs)⟩

end Charge

end PauliReadout.Whole
