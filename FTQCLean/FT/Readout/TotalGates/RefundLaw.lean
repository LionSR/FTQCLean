/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Refund

/-!
# The fraction of payloads permitting a given gate reduction

In units of `(7/3)√k/g` the refund and the next upgrade are
asymptotically uniform below the cube root. More generally when
`g³/k → z` the frequency bounds shift by at most `18z/343`.
-/

open Filter Real Topology StabCode.Work StabCode.Work.CubicSurplus StabCode.Work.Whole

namespace PauliReadout.Whole

open Cubic
open CeilingGrid Critical

namespace Charge

private theorem reflect {P : ℕ → Prop} {x y : ℝ}
    (hp : Band (fraction P) (clip x) (clip y)) :
    Band (fraction (fun k => ¬ P k)) (clip (1 - y)) (clip (1 - x)) := by
  have he (t : ℝ) : clip (1 - t) = 1 - clip t := by
    unfold clip
    simp only [min_def, max_def]
    split_ifs <;> linarith
  have h : Band (fun _ : ℕ => (1 : ℝ)) 1 1 := tendsto_order.mp tendsto_const_nhds
  rw [he, he]
  exact (h.sub hp).congr (fraction_complement _)

/-- Gate count in units of the local price step. -/
noncomputable def scaled (g : ℕ → ℝ) (d : ℕ → ℕ) (k : ℕ) := d k * slope g k

/-- Whole part of the cost per unit of weight. -/
noncomputable def level (b : Charge) (g : ℕ → ℝ) (R : ℕ → ℕ → ℕ → ℕ) (w k : ℕ) : ℝ :=
  (b.optimum g R k / w : ℕ)

variable (b : Charge) {g : ℕ → ℝ} {z : ℝ} {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ}
  (h : GateSurplus g) (hz : Tendsto (second g) atTop (𝓝 z))
  (r : ResourceCost R w) (hw : 0 < w)

include h hz r hw

theorem refund_error :
    Band (fun k => scaled g (b.refund g R) k - deviation g (b.level g R w) k)
      (b.lower z) (b.upper z) := by
  apply (b.price_bounds h hz r hw (b.optimum_near h hz r hw)).congr
  filter_upwards [b.valid h hz r hw] with k hk
  rw [scaled, refund, Nat.cast_sub hk.affordable]
  rfl

theorem upgrade_error :
    Band (fun k => 1 - scaled g (b.upgrade g R w) k - deviation g (b.level g R w) k)
      (b.lower z) (b.upper z) := by
  have hc := b.optimum_near h hz r hw
  apply (b.price_bounds h hz r hw (near_lower hc)).congr
  filter_upwards [b.valid h hz r hw, (hc.large h).eventually (eventually_ge_atTop 1)]
    with k hv hk
  rw [priceError, scaled, upgrade, Nat.cast_sub (hv.strict hw).le, shift_down, Nat.cast_sub hk,
    Nat.cast_one, deviation, level]
  ring

variable (hs : Slow (first g))
include hs

/-- The requested gate cut is feasible with the same optimum. -/
theorem refund_frequency (x : ℝ) :
    Band (fraction (fun k => x ≤ scaled g (b.refund g R) k))
      (clip (1 - x - 18 / 343 * z)) (clip (1 - x + 18 / 343 * z)) := by
  have hp : Measured g (b.level g R w) (b.lower z) (b.upper z) := b.measured r hw h hz
  have ht := reflect (hp.frequency_of_error h hs (b.refund_error h hz r hw)
    (P := fun k => scaled g (b.refund g R) k < x) (x := x) (fun _ => id) (fun _ he => he.le))
  simp only [not_lt] at ht
  rw [show 1 - (x + b.upper z - b.lower z) = 1 - x - 18 / 343 * z by linarith [b.spread z],
    show 1 - (x + b.lower z - b.upper z) = 1 - x + 18 / 343 * z by linarith [b.spread z]] at ht
  exact ht

/-- The requested gate increase suffices to save the next unit. -/
theorem upgrade_frequency (x : ℝ) :
    Band (fraction (fun k => scaled g (b.upgrade g R w) k ≤ x))
      (clip (x - 18 / 343 * z)) (clip (x + 18 / 343 * z)) := by
  have hp : Measured g (b.level g R w) (b.lower z) (b.upper z) := b.measured r hw h hz
  have ht := reflect (hp.frequency_of_error h hs (b.upgrade_error h hz r hw)
    (P := fun k => x < scaled g (b.upgrade g R w) k) (x := 1 - x)
    (fun _ he => (sub_lt_sub_iff_left _).mp he)
    (fun _ he => sub_le_sub_left he.le _))
  simp only [not_lt] at ht
  rw [show 1 - (1 - x + b.upper z - b.lower z) = x - 18 / 343 * z by linarith [b.spread z],
    show 1 - (1 - x + b.lower z - b.upper z) = x + 18 / 343 * z by linarith [b.spread z]] at ht
  exact ht

omit hz in
theorem uniform (hzero : Tendsto (second g) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fraction (fun k => x ≤ scaled g (b.refund g R) k)) atTop (𝓝 (clip (1 - x))) ∧
    Tendsto (fraction (fun k => scaled g (b.upgrade g R w) k ≤ x)) atTop (𝓝 (clip x)) := by
  have hd := b.refund_frequency h hzero r hw hs x
  have hu := b.upgrade_frequency h hzero r hw hs x
  simp only [mul_zero, add_zero, sub_zero] at hd hu
  exact ⟨tendsto_order.mpr hd, tendsto_order.mpr hu⟩

end Charge

end PauliReadout.Whole
