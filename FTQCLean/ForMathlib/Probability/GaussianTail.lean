/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Gaussian tail bounds (Mills' ratio)

Write `G(t) = exp(-t²/2)` and `T(x) = ∫_x^∞ G`, so that `P(Z > x) = T(x)/√(2π)` for a standard
Gaussian `Z`. For `x > 0`:

* `GaussianTail.integral_mul_exp` : `∫_x^∞ t G(t) dt = G(x)`.
* `GaussianTail.tail_le` (Mills' ratio, upper bound) : `T(x) ≤ G(x)/x`, since `G(t) ≤ (t/x) G(t)`
  for `t ≥ x`.
* `GaussianTail.le_tail` (lower bound) : `x/(1+x²) G(x) ≤ T(x)`. With
  `g(t) = t/(1+t²) G(t)` one has `-g'(t) = G(t)(1 - 2/(1+t²)²) ≤ G(t)`.
* `GaussianTail.tail_le_exp` : `T(x) ≤ √(2π) G(x)` for `x ≥ 0`, as
  `G(t) ≤ G(x) G(t - x)` for `t ≥ x ≥ 0`.

Together, `x/(1+x²) ≤ T(x)/G(x) ≤ 1/x`, so `T(x) ∼ G(x)/x` as `x → ∞`.
-/

open Real MeasureTheory Set Filter Topology

namespace GaussianTail

/-- The Gaussian kernel `exp(-t²/2)`. -/
noncomputable def G (t : ℝ) : ℝ := exp (-(1 / 2) * t ^ 2)

lemma G_pos (t : ℝ) : 0 < G t := exp_pos _

lemma integrable_G : Integrable G := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)

lemma integrable_mul_G : Integrable fun t => t * G t :=
  integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)

lemma tendsto_G : Tendsto G atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => (1 / 2) * t ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)
  have := tendsto_exp_neg_atTop_nhds_zero.comp h
  refine this.congr fun t => ?_
  simp only [Function.comp, G, neg_mul]

lemma hasDerivAt_G (t : ℝ) : HasDerivAt G (-(t * G t)) t := by
  have h := ((hasDerivAt_pow 2 t).const_mul (-(1 / 2) : ℝ)).exp
  rw [show G = fun t => exp (-(1 / 2) * t ^ 2) from rfl]
  convert h using 1
  push_cast
  ring

/-- `∫_x^∞ t exp(-t²/2) dt = exp(-x²/2)`. -/
theorem integral_mul_exp (x : ℝ) : ∫ t in Ioi x, t * G t = G x := by
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (f := -G) (m := 0) (a := x)
    (fun t _ => by simpa using (hasDerivAt_G t).neg) integrable_mul_G.integrableOn
    (by have := tendsto_G.neg; rw [neg_zero] at this; exact this)
  rw [this, zero_sub, Pi.neg_apply, neg_neg]

/-- **Mills' ratio, upper bound.** `∫_x^∞ exp(-t²/2) dt ≤ exp(-x²/2) / x` for `x > 0`. -/
theorem tail_le {x : ℝ} (hx : 0 < x) : ∫ t in Ioi x, G t ≤ G x / x := by
  calc ∫ t in Ioi x, G t ≤ ∫ t in Ioi x, x⁻¹ * (t * G t) := by
        refine setIntegral_mono_on integrable_G.integrableOn
          (integrable_mul_G.integrableOn.const_mul _) measurableSet_Ioi fun t ht => ?_
        rw [← mul_assoc, ← div_eq_inv_mul]
        exact le_mul_of_one_le_left (G_pos t).le ((one_le_div hx).mpr (le_of_lt ht))
    _ = G x / x := by rw [integral_const_mul, integral_mul_exp, inv_mul_eq_div]

lemma continuous_G : Continuous G := by unfold G; fun_prop

lemma one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

/-- The derivative of `-t/(1+t²) G(t)`. -/
lemma hasDerivAt_aux (t : ℝ) :
    HasDerivAt (fun t => -(t / (1 + t ^ 2) * G t)) (G t * (1 - 2 / (1 + t ^ 2) ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t / (1 + t ^ 2))
      ((1 * (1 + t ^ 2) - t * (2 * t)) / (1 + t ^ 2) ^ 2) t := by
    have := (hasDerivAt_id' t).div ((hasDerivAt_pow 2 t).const_add 1) (one_add_sq_pos t).ne'
    convert this using 1
    push_cast
    ring
  convert (h1.mul (hasDerivAt_G t)).neg using 1
  have := (one_add_sq_pos t).ne'
  field_simp
  ring

lemma aux_le (t : ℝ) : G t * (1 - 2 / (1 + t ^ 2) ^ 2) ≤ G t := by
  have : 0 < 2 / (1 + t ^ 2) ^ 2 := by have := one_add_sq_pos t; positivity
  nlinarith [G_pos t]

lemma abs_aux_le (t : ℝ) : |G t * (1 - 2 / (1 + t ^ 2) ^ 2)| ≤ G t := by
  have h0 : 0 < 2 / (1 + t ^ 2) ^ 2 := by have := one_add_sq_pos t; positivity
  have h2 : 2 / (1 + t ^ 2) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by have := one_add_sq_pos t; positivity)]
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  rw [abs_mul, abs_of_pos (G_pos t)]
  have : |1 - 2 / (1 + t ^ 2) ^ 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [G_pos t]

/-- **Mills' ratio, lower bound.** `x/(1+x²) exp(-x²/2) ≤ ∫_x^∞ exp(-t²/2) dt`. -/
theorem le_tail (x : ℝ) : x / (1 + x ^ 2) * G x ≤ ∫ t in Ioi x, G t := by
  have hint : IntegrableOn (fun t => G t * (1 - 2 / (1 + t ^ 2) ^ 2)) (Ioi x) := by
    refine Integrable.mono' integrable_G.integrableOn ?_ ?_
    · have hc : Continuous fun t : ℝ => (1 + t ^ 2) ^ 2 := by fun_prop
      refine (Continuous.aestronglyMeasurable ?_)
      exact continuous_G.mul (continuous_const.sub (continuous_const.div hc
        fun t => (pow_pos (one_add_sq_pos t) 2).ne'))
    · exact Eventually.of_forall fun t => by rw [Real.norm_eq_abs]; exact abs_aux_le t
  have hlim : Tendsto (fun t => -(t / (1 + t ^ 2) * G t)) atTop (𝓝 0) := by
    have h : Tendsto (fun t => t / (1 + t ^ 2) * G t) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ tendsto_G
      · filter_upwards [eventually_ge_atTop 0] with t ht
        exact mul_nonneg (div_nonneg ht (one_add_sq_pos t).le) (G_pos t).le
      · filter_upwards [eventually_ge_atTop 0] with t ht
        refine mul_le_of_le_one_left (G_pos t).le ?_
        rw [div_le_one (one_add_sq_pos t)]
        nlinarith [sq_nonneg (t - 1)]
    simpa using h.neg
  have := integral_Ioi_of_hasDerivAt_of_tendsto' (a := x) (fun t _ => hasDerivAt_aux t) hint hlim
  rw [zero_sub, neg_neg] at this
  rw [← this]
  exact setIntegral_mono_on hint integrable_G.integrableOn measurableSet_Ioi fun t _ => aux_le t

lemma G_le_mul {x t : ℝ} (hx : 0 ≤ x) (ht : x ≤ t) : G t ≤ G x * G (t - x) := by
  unfold G
  rw [← exp_add, exp_le_exp]
  nlinarith [mul_nonneg hx (sub_nonneg.mpr ht)]

/-- `∫_x^∞ exp(-t²/2) dt ≤ √(2π) exp(-x²/2)` for `x ≥ 0`. -/
theorem tail_le_exp {x : ℝ} (hx : 0 ≤ x) : ∫ t in Ioi x, G t ≤ √(2 * π) * G x := by
  have hint : Integrable fun t => G (t - x) := integrable_G.comp_sub_right x
  calc ∫ t in Ioi x, G t ≤ ∫ t in Ioi x, G x * G (t - x) :=
        setIntegral_mono_on integrable_G.integrableOn (hint.integrableOn.const_mul _)
          measurableSet_Ioi fun t ht => G_le_mul hx (le_of_lt ht)
    _ = G x * ∫ t in Ioi x, G (t - x) := integral_const_mul _ _
    _ ≤ G x * ∫ t, G (t - x) := by
        refine mul_le_mul_of_nonneg_left ?_ (G_pos x).le
        exact setIntegral_le_integral hint (Eventually.of_forall fun t => (G_pos _).le)
    _ = √(2 * π) * G x := by
        rw [integral_sub_right_eq_self G x, mul_comm]
        congr 1
        rw [show G = fun t => exp (-(1 / 2) * t ^ 2) from rfl, integral_gaussian]
        congr 1
        field_simp

end GaussianTail
