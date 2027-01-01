/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Cap
import FTQCLean.Stabilizer.CheckCost.TotalGates.Rates
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.FastSpectrum
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Oscillation

/-!
# The extra gates required by a resource cap

At a cap of `3⌊√k⌋ - m` per unit of cost, saving a diverging
`m = o(√k)` costs `(√42/3 + o(1)) √m k^(1/4)` gates above the
unconstrained minimum. The saving in register length and the
fourth-root oscillation of the minimum are both lower order.
-/

open Filter Real Topology StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout.ResourceCost

variable {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ} {m : ℕ → ℕ}

private theorem length_negligible (hm : Tendsto (fun k => (m k : ℝ) / k.sqrt) atTop (𝓝 0))
    (hg : Tendsto m atTop atTop) :
    Tendsto (fun k => (m k : ℝ) / (√(m k : ℝ) * √√(k : ℝ))) atTop (𝓝 0) := by
  have h := (hm.mul FastWindow.floor_ratio).sqrt
  rw [zero_mul, Real.sqrt_zero] at h
  apply h.congr'
  filter_upwards [hg.eventually (eventually_gt_atTop 0),
    FastWindow.root_tends.eventually (eventually_gt_atTop 0)] with k hp hk
  have ht : (k.sqrt : ℝ) ≠ 0 := by positivity
  have hu : √(m k : ℝ) ≠ 0 := by positivity
  rw [← mul_div_assoc, div_mul_cancel₀ _ ht, Real.sqrt_div (by positivity)]
  conv_rhs => lhs; rw [← Real.sq_sqrt (Nat.cast_nonneg (m k)), sq]
  rw [mul_div_mul_left _ _ hu]

variable (r : ResourceCost R w) (hw : 0 < w)
include r hw

theorem cap_oscillation :
    let f := fun k => capExcess k (3 * k.sqrt + 1) R w
    liminf (scaled f) atTop = √56 / 3 ∧ limsup (scaled f) atTop = √182 / 3 := by
  intro f
  have h : ∀ᶠ k in atTop, Window k (f k) := eventually_large.mono fun _ => r.tight_window hw
  exact ⟨Window.lower_envelope h, Window.upper_envelope h⟩

theorem cap_spectrum (m : ℕ) (x : ℝ) :
    MapClusterPt x atTop (scaled fun k => capExcess k (3 * k.sqrt - m) R w) ↔
      √(98 + 42 * (m : ℝ)) / 3 ≤ x ∧ x ≤ √(224 + 42 * (m : ℝ)) / 3 := by
  have h := FastWindow.eventually_room (m := fun _ => m)
    ((tendsto_natCast_atTop_atTop.comp FastWindow.root_tends).const_div_atTop _)
  exact FastWindow.spectrum (h.mono fun _ => r.fast_window hw) x

/-- Compare actual gate counts over all lengths. The reference
circuit is optimal with no cap on depth, controls or spare sites. -/
theorem gatesAtCost_growing (hm : Tendsto (fun k => (m k : ℝ) / k.sqrt) atTop (𝓝 0))
    (hg : Tendsto m atTop atTop) :
    Tendsto (fun k => ((gatesAtCost k (w * (3 * k.sqrt - m k)) R : ℝ) - totalWork k) /
      (√(m k : ℝ) * √√(k : ℝ))) atTop (𝓝 (√42 / 3)) := by
  let f := fun k => capExcess k (3 * k.sqrt - m k) R w
  have hs := FastWindow.eventually_room hm
  have hc := FastWindow.growing (f := f) (hs.mono fun _ => r.fast_window hw) hm hg
  have hu := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hg)
  have hl := hc.sub ((length_negligible hm hg).add (hu.const_div_atTop 7))
  rw [zero_add, sub_zero] at hl
  have hb : ∀ᶠ k in atTop,
      correction k (f k) - ((m k : ℝ) + 7 * √√(k : ℝ)) ≤
        (gatesAtCost k (w * (3 * k.sqrt - m k)) R : ℝ) - totalWork k ∧
      (gatesAtCost k (w * (3 * k.sqrt - m k)) R : ℝ) - totalWork k ≤ correction k (f k) := by
    filter_upwards [hs, TotalGates.eventually_between, eventually_ge_atTop 1] with k hk ht hp
    have hd := Direct.faster hk (A := 3 * k.sqrt - m k) le_rfl (by omega)
    have hb := peak_size (ρ := m k + 1) hk
    have hl := (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 4200 ≤ 5500)) _).trans hb
    rw [← Nat.add_sub_add_right (3 * k.sqrt) 1 (m k)] at hd
    have he := (r.cap_price hw hl hd).1
    rw [Nat.add_sub_add_right] at he
    have hf : (gatesAtCost k (w * (3 * k.sqrt - m k)) R : ℝ) =
        3 * k + (3 * (k.sqrt : ℝ) - m k) + f k := by
      rw [he, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)]
      push_cast
      rfl
    have hx : 1 ≤ √√(k : ℝ) :=
      Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by exact_mod_cast hp))
    unfold correction
    unfold totalCorrection at ht
    constructor
    · linarith only [ht.2, hf, hx, Real.real_sqrt_le_nat_sqrt_succ (a := k)]
    linarith only [ht.1, hf, hx, Real.nat_sqrt_le_real_sqrt (a := k),
      Nat.cast_nonneg (α := ℝ) (m k)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hc ?_ ?_
  · filter_upwards [hb, eventually_gt_atTop 0] with k hk hp
    have he : (7 : ℝ) / √(m k : ℝ) =
        7 * √√(k : ℝ) / (√(m k : ℝ) * √√(k : ℝ)) :=
      (mul_div_mul_right _ _ (by positivity : √√(k : ℝ) ≠ 0)).symm
    simp only [Function.comp_apply, he, ← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right hk.1 (by positivity)
  filter_upwards [hb] with k hk
  exact div_le_div_of_nonneg_right hk.2 (by positivity)

end PauliReadout.ResourceCost
