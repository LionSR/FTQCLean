/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination

/-!
# Classical three-variable inequalities

* `schur`: Schur's inequality `x^t (x-y)(x-z) + y^t (y-x)(y-z) + z^t (z-x)(z-y) ≥ 0`
  for `x, y, z ≥ 0` and real `t ≥ 0`;
* `schur_pow`: the same with a natural-number exponent;
* `nesbitt`: `a/(b+c) + b/(c+a) + c/(a+b) ≥ 3/2` for positive reals;
* `hlawka`: Hlawka's inequality
  `‖x+y‖ + ‖y+z‖ + ‖z+x‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x+y+z‖` in a real inner product space.
-/

namespace ClassicalInequalities

open Real

/-- The ordered case `z ≤ y ≤ x` of Schur's inequality, for any monotone weight. -/
theorem schur_of_le {f : ℝ → ℝ} (hf0 : ∀ u, 0 ≤ u → 0 ≤ f u)
    (hfm : ∀ u v, 0 ≤ u → u ≤ v → f u ≤ f v) {x y z : ℝ} (hz : 0 ≤ z) (hzy : z ≤ y)
    (hyx : y ≤ x) :
    0 ≤ f x * (x - y) * (x - z) + f y * (y - x) * (y - z) + f z * (z - x) * (z - y) := by
  have h1 : f y ≤ f x := hfm y x (hz.trans hzy) hyx
  have h2 : 0 ≤ f y := hf0 y (hz.trans hzy)
  have h3 : 0 ≤ f z := hf0 z hz
  have e1 : 0 ≤ (x - y) * (f x * (x - z) - f y * (y - z)) := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0:ℝ) ≤ y - z)]
  have e2 : 0 ≤ f z * ((x - z) * (y - z)) :=
    mul_nonneg h3 (mul_nonneg (by linarith) (by linarith))
  nlinarith [e1, e2]

/-- Schur's inequality for any nonnegative monotone weight `f` on `[0, ∞)`. -/
theorem schur_gen {f : ℝ → ℝ} (hf0 : ∀ u, 0 ≤ u → 0 ≤ f u)
    (hfm : ∀ u v, 0 ≤ u → u ≤ v → f u ≤ f v) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) :
    0 ≤ f x * (x - y) * (x - z) + f y * (y - x) * (y - z) + f z * (z - x) * (z - y) := by
  rcases le_total x y with hxy | hxy <;> rcases le_total y z with hyz | hyz <;>
    rcases le_total x z with hxz | hxz <;>
    first
    | linarith [schur_of_le (x := x) (y := y) (z := z) hf0 hfm (by assumption)
        (by assumption) (by assumption)]
    | linarith [schur_of_le (x := x) (y := z) (z := y) hf0 hfm (by assumption)
        (by assumption) (by assumption)]
    | linarith [schur_of_le (x := y) (y := x) (z := z) hf0 hfm (by assumption)
        (by assumption) (by assumption)]
    | linarith [schur_of_le (x := y) (y := z) (z := x) hf0 hfm (by assumption)
        (by assumption) (by assumption)]
    | linarith [schur_of_le (x := z) (y := x) (z := y) hf0 hfm (by assumption)
        (by assumption) (by assumption)]
    | linarith [schur_of_le (x := z) (y := y) (z := x) hf0 hfm (by assumption)
        (by assumption) (by assumption)]

/-- **Schur's inequality** with a real exponent `t ≥ 0`. -/
theorem schur {t : ℝ} (ht : 0 ≤ t) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ x ^ t * (x - y) * (x - z) + y ^ t * (y - x) * (y - z) + z ^ t * (z - x) * (z - y) :=
  schur_gen (f := fun u => u ^ t) (fun _ hu => rpow_nonneg hu t)
    (fun _ _ hu huv => rpow_le_rpow hu huv ht) hx hy hz

/-- **Schur's inequality** with a natural-number exponent. -/
theorem schur_pow (t : ℕ) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ x ^ t * (x - y) * (x - z) + y ^ t * (y - x) * (y - z) + z ^ t * (z - x) * (z - y) :=
  schur_gen (f := fun u => u ^ t) (fun _ hu => pow_nonneg hu t)
    (fun _ _ hu huv => pow_le_pow_left₀ hu huv t) hx hy hz

/-- The degree-three case of Schur's inequality in expanded form. -/
theorem schur_cubic {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * (x + y) + y * z * (y + z) + z * x * (z + x) ≤
      x ^ 3 + y ^ 3 + z ^ 3 + 3 * x * y * z := by
  have := schur_pow 1 hx hy hz
  nlinarith [this]

/-- **Nesbitt's inequality.** -/
theorem nesbitt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    3 / 2 ≤ a / (b + c) + b / (c + a) + c / (a + b) := by
  rw [div_add_div _ _ (by positivity) (by positivity),
    div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a), mul_pos ha hb,
    mul_pos hb hc, mul_pos hc ha, mul_pos (mul_pos ha hb) hc,
    mul_nonneg ha.le (sq_nonneg (b - c)), mul_nonneg hb.le (sq_nonneg (c - a)),
    mul_nonneg hc.le (sq_nonneg (a - b))]

section Hlawka

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic identity behind Hlawka's inequality. -/
theorem norm_sq_add_three (x y z : E) :
    ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + ‖x + y + z‖ ^ 2 =
      ‖x + y‖ ^ 2 + ‖y + z‖ ^ 2 + ‖z + x‖ ^ 2 := by
  have h1 := norm_add_sq_real (x + y) z
  have h2 := norm_add_sq_real x y
  have h3 := norm_add_sq_real y z
  have h4 := norm_add_sq_real z x
  rw [inner_add_left] at h1
  rw [real_inner_comm x z] at h4
  linarith

/-- **Hlawka's inequality** in a real inner product space. -/
theorem hlawka (x y z : E) :
    ‖x + y‖ + ‖y + z‖ + ‖z + x‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ + ‖x + y + z‖ := by
  have hid := norm_sq_add_three x y z
  have ha0 := norm_nonneg x; have hb0 := norm_nonneg y; have hc0 := norm_nonneg z
  have hd0 := norm_nonneg (x + y + z)
  set a := ‖x‖; set b := ‖y‖; set c := ‖z‖; set d := ‖x + y + z‖
  set p := ‖x + y‖; set q := ‖y + z‖; set r := ‖z + x‖
  have t1 : 0 ≤ a + b - p := by linarith [norm_add_le x y]
  have t2 : 0 ≤ b + c - q := by linarith [norm_add_le y z]
  have t3 : 0 ≤ c + a - r := by linarith [norm_add_le z x]
  have u1 : 0 ≤ c - p + d := by
    have := norm_sub_le (x + y + z) z
    rw [add_sub_cancel_right] at this; linarith
  have u2 : 0 ≤ a - q + d := by
    have := norm_sub_le (x + y + z) x
    rw [show x + y + z - x = y + z by abel] at this; linarith
  have u3 : 0 ≤ b - r + d := by
    have := norm_sub_le (x + y + z) y
    rw [show x + y + z - y = z + x by abel] at this; linarith
  have key : (a + b + c + d - p - q - r) * (a + b + c + d) =
      (a + b - p) * (c - p + d) + (b + c - q) * (a - q + d) + (c + a - r) * (b - r + d) := by
    linear_combination hid
  have hs : 0 ≤ a + b + c + d := by positivity
  have hprod : 0 ≤ (a + b + c + d - p - q - r) * (a + b + c + d) := by
    rw [key]; have := mul_nonneg t1 u1; have := mul_nonneg t2 u2; have := mul_nonneg t3 u3
    linarith
  rcases hs.lt_or_eq with hs | hs
  · nlinarith [(mul_nonneg_iff_of_pos_right hs).1 hprod]
  · have ha : a = 0 := by linarith
    have hb : b = 0 := by linarith
    have hc : c = 0 := by linarith
    linarith

end Hlawka

end ClassicalInequalities
