/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Binary entropy at inverse-logarithmically diluted density

An elementary estimate with its finite correction, and the limit
of `y H(a/(y log y))`. All logarithms are natural.
-/

open Filter Topology

namespace Real

/-- The contribution of the zero outcome is between zero and `p`. -/
theorem rare_entropy_bounds {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    p * log p⁻¹ ≤ binEntropy p ∧ binEntropy p ≤ p * log p⁻¹ + p := by
  rw [binEntropy]
  have hv := sub_pos.mpr hp'
  refine ⟨le_add_of_nonneg_right (mul_nonneg hv.le ?_), add_le_add_right ?_ _⟩
  · rw [log_inv]
    exact neg_nonneg.mpr (log_nonpos hv.le (by linarith))
  have hi := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hv)) hv.le
  rw [mul_sub, mul_inv_cancel₀ hv.ne', mul_one] at hi
  linarith

/-- At a diverging number of checks per nat, the weight scale is
the log length divided by the log of the number of checks per nat. -/
theorem tendsto_rare_entropy {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y => y * binEntropy (a / (y * log y))) atTop (𝓝 a) := by
  let m (y : ℝ) := a * (1 + log (log y) / log y - log a / log y)
  have hl : Tendsto m atTop (𝓝 a) := by
    have hh := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
    simpa only [m, Function.comp_def, id_eq, add_zero, sub_zero, mul_one]
      using ((hh.const_add 1).sub (tendsto_log_atTop.const_div_atTop (log a))).const_mul a
  have hu := hl.add (tendsto_log_atTop.const_div_atTop a)
  rw [add_zero] at hu
  have hb : ∀ᶠ y : ℝ in atTop, m y ≤ y * binEntropy (a / (y * log y)) ∧
      y * binEntropy (a / (y * log y)) ≤ m y + a / log y := by
    filter_upwards [eventually_gt_atTop 1,
      (tendsto_id.atTop_mul_atTop₀ tendsto_log_atTop).eventually
        (eventually_gt_atTop a)] with y hy ht
    have hy' : 0 < y := by linarith
    have hlog := log_pos hy
    have hi : a / (y * log y) < 1 := (div_lt_one (by positivity)).mpr ht
    have he : m y = y * (a / (y * log y) * log (a / (y * log y))⁻¹) := by
      unfold m
      rw [log_inv, log_div ha.ne' (by positivity), log_mul hy'.ne' hlog.ne']
      field_simp
      ring
    obtain ⟨h₁, h₂⟩ := rare_entropy_bounds (by positivity) hi
    rw [he]
    refine ⟨mul_le_mul_of_nonneg_left h₁ hy'.le, (mul_le_mul_of_nonneg_left h₂ hy'.le).trans_eq ?_⟩
    rw [mul_add]
    congr 1
    field_simp
  exact hl.squeeze' hu (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end Real
