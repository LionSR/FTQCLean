/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From finite square-root estimates to leading coefficients

Bounds with integer square roots are convenient for certificates.
They give the same leading coefficient in the real normalization,
even with an additive fourth-root term and a constant.
-/

open Filter Real Topology

namespace Nat

private theorem sqrt_error_limit (c d : ℝ) :
    Tendsto (fun n : ℕ => (c * √√(n : ℝ) + d) / √(n : ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hh := ((Real.tendsto_sqrt_atTop.comp ht).const_div_atTop c).add (ht.const_div_atTop d)
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : 0 < (n : ℝ) := by positivity
  simp only [Function.comp_apply]
  field_simp
  linarith [congrArg (c * ·) (Real.sq_sqrt (Real.sqrt_nonneg (n : ℝ)))]

/-- A fourth-root remainder does not affect a square-root leading
coefficient. Both the ratio and the error bounds can be certified
by natural number inequalities. -/
theorem tendsto_of_fourth_root_error {f : ℕ → ℕ} {a b c d : ℕ} (ha : 0 < a)
    (h : ∀ᶠ n in atTop, b * n.sqrt ≤ a * f n + c * n.sqrt.sqrt + d ∧
      a * f n ≤ b * n.sqrt + c * n.sqrt.sqrt + d) :
    Tendsto (fun n : ℕ => (f n : ℝ) / √(n : ℝ)) atTop (𝓝 ((b : ℝ) / a)) := by
  have hc := sqrt_error_limit c (d + (b : ℝ))
  have hl := hc.const_sub (b : ℝ)
  have hu := hc.const_add (b : ℝ)
  rw [sub_zero] at hl
  rw [add_zero] at hu
  have hx : ∀ᶠ n : ℕ in atTop,
      (b : ℝ) - (c * √√(n : ℝ) + (d + (b : ℝ))) / √(n : ℝ) ≤ a * (f n : ℝ) / √(n : ℝ) ∧
      (a : ℝ) * f n / √(n : ℝ) ≤ b + (c * √√(n : ℝ) + (d + (b : ℝ))) / √(n : ℝ) := by
    filter_upwards [h, eventually_gt_atTop 0] with n ⟨hl', hu'⟩ hn
    have hn' : 0 < (n : ℝ) := by positivity
    have hl'' : (b : ℝ) * n.sqrt ≤ a * (f n : ℝ) + c * (n.sqrt.sqrt : ℝ) + d :=
      by exact_mod_cast hl'
    have hu'' : (a : ℝ) * f n ≤ b * (n.sqrt : ℝ) + c * (n.sqrt.sqrt : ℝ) + d :=
      by exact_mod_cast hu'
    have hb := mul_le_mul_of_nonneg_left (Real.nat_sqrt_le_real_sqrt (a := n)) (cast_nonneg b)
    have hb' := mul_le_mul_of_nonneg_left (Real.real_sqrt_le_nat_sqrt_succ (a := n)) (cast_nonneg b)
    have hh := mul_le_mul_of_nonneg_left
      ((Real.nat_sqrt_le_real_sqrt (a := n.sqrt)).trans
        (Real.sqrt_le_sqrt Real.nat_sqrt_le_real_sqrt)) (cast_nonneg c)
    constructor <;> field_simp <;> linarith [show 0 ≤ (b : ℝ) from cast_nonneg b]
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hx.mono fun _ h => h.1) (hx.mono fun _ h => h.2)
  refine (ht.div_const (a : ℝ)).congr' (Eventually.of_forall fun n => ?_)
  have : (a : ℝ) ≠ 0 := by positivity
  change (a : ℝ) * f n / √(n : ℝ) / a = _
  rw [div_right_comm, mul_div_cancel_left₀ _ this]

end Nat
