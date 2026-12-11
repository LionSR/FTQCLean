/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.Softmax
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Fin.VecNotation

/-!
# Logistic regression: sigmoid, softplus and the logistic loss

The logistic loss of a margin `m = y ⟨w, x⟩` (`y = ±1`) is `softplus (-m)`,
`softplus z = log (1 + exp z)`, whose derivative is the sigmoid `σ` (`Real.sigmoid`).

* `Logistic.hasDerivAt_softplus`: `softplus' = σ`; `Logistic.sigmoid_mul_one_sub_le`:
  `σ' = σ (1 - σ) ≤ 1/4`, so softplus is `1/4`-smooth.
* `Logistic.convexOn_softplus`: softplus is convex.
* `Logistic.max_le_softplus`, `Logistic.softplus_le`:
  `max 0 z ≤ softplus z ≤ max 0 z + log 2` (smooth ReLU); `Logistic.softplus_sub_neg`:
  `softplus z - softplus (-z) = z`.
* `Logistic.zero_one_le`: the logistic loss (in bits) upper-bounds the 0-1 loss, so it is a
  convex surrogate for classification.
* `Logistic.convexOn_loss`, `Logistic.hasDerivAt_loss`: the logistic-regression loss
  `w ↦ softplus (-y ⟨w, x⟩)` is convex in the weights, with gradient `-y σ(-y ⟨w, x⟩) x`.
* `Logistic.sigmoid_eq_softmax`: the sigmoid is the two-class softmax.

## References

* T. Hastie, R. Tibshirani, J. Friedman, *The Elements of Statistical Learning*, 2nd ed.,
  Springer (2009), §4.4.
* P. L. Bartlett, M. I. Jordan, J. D. McAuliffe, *Convexity, classification, and risk bounds*,
  J. Amer. Statist. Assoc. 101 (2006), 138–156.
-/

open Real Finset

namespace Logistic

/-- `softplus z = log (1 + exp z)`. -/
noncomputable def softplus (z : ℝ) : ℝ := log (1 + exp z)

theorem one_add_exp_pos (z : ℝ) : 0 < 1 + exp z := by positivity

theorem softplus_pos (z : ℝ) : 0 < softplus z :=
  log_pos (by linarith [exp_pos z])

theorem softplus_sub_neg (z : ℝ) : softplus z - softplus (-z) = z := by
  have h : 1 + exp z = exp z * (1 + exp (-z)) := by
    rw [mul_add, mul_one, ← exp_add, add_neg_cancel, exp_zero, add_comm]
  rw [softplus, softplus, h, log_mul (exp_pos z).ne' (one_add_exp_pos _).ne', log_exp]
  ring

theorem max_le_softplus (z : ℝ) : max 0 z ≤ softplus z := by
  refine max_le (softplus_pos z).le ?_
  calc z = log (exp z) := (log_exp z).symm
    _ ≤ softplus z := log_le_log (exp_pos z) (by linarith [exp_pos z])

theorem softplus_le (z : ℝ) : softplus z ≤ max 0 z + log 2 := by
  rcases le_total z 0 with hz | hz
  · rw [max_eq_left hz, zero_add, softplus]
    exact log_le_log (one_add_exp_pos z) (by linarith [exp_le_one_iff.2 hz])
  · rw [max_eq_right hz, softplus]
    calc log (1 + exp z) ≤ log (2 * exp z) :=
          log_le_log (one_add_exp_pos z) (by linarith [one_le_exp_iff.2 hz])
      _ = z + log 2 := by rw [log_mul two_ne_zero (exp_pos z).ne', log_exp, add_comm]

/-- **The derivative of softplus is the sigmoid.** -/
theorem hasDerivAt_softplus (z : ℝ) : HasDerivAt softplus (sigmoid z) z := by
  have h := ((hasDerivAt_exp z).const_add 1).log (one_add_exp_pos z).ne'
  refine h.congr_deriv ?_
  rw [sigmoid_def, div_eq_iff (one_add_exp_pos z).ne', inv_mul_eq_div, eq_div_iff
    (by positivity), mul_add, mul_one, ← exp_add, add_neg_cancel, exp_zero, add_comm]

theorem deriv_softplus : deriv softplus = sigmoid :=
  funext fun z => (hasDerivAt_softplus z).deriv

/-- `σ (1 - σ) ≤ 1/4`: the sigmoid is `1/4`-Lipschitz and softplus is `1/4`-smooth. -/
theorem sigmoid_mul_one_sub_le (z : ℝ) : sigmoid z * (1 - sigmoid z) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (sigmoid z - 1 / 2)]

/-- **Softplus is convex.** -/
theorem convexOn_softplus : ConvexOn ℝ Set.univ softplus := by
  refine MonotoneOn.convexOn_of_deriv convex_univ
    (fun z _ => (hasDerivAt_softplus z).continuousAt.continuousWithinAt)
    (fun z _ => (hasDerivAt_softplus z).differentiableAt.differentiableWithinAt) ?_
  rw [deriv_softplus]
  exact sigmoid_monotone.monotoneOn _

/-- **The logistic loss in bits bounds the 0-1 loss**: `1[z ≤ 0] ≤ softplus (-z) / log 2`. -/
theorem zero_one_le (z : ℝ) : (if z ≤ 0 then 1 else 0) ≤ softplus (-z) / log 2 := by
  have hl : 0 < log 2 := log_pos one_lt_two
  split_ifs with hz
  · rw [le_div_iff₀ hl, one_mul, softplus]
    exact log_le_log two_pos (by linarith [one_le_exp_iff.2 (neg_nonneg.2 hz)])
  · exact div_nonneg (softplus_pos _).le hl.le

/-- The sigmoid is the two-class softmax. -/
theorem sigmoid_eq_softmax (z : ℝ) : sigmoid z = Softmax.softmax ![z, 0] 0 := by
  rw [Softmax.softmax_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, exp_zero]
  have key : exp z + 1 = exp z * (1 + exp (-z)) := by
    rw [mul_add, mul_one, ← exp_add, add_neg_cancel, exp_zero]
  rw [key, sigmoid_def, ← div_div, div_self (exp_pos z).ne', one_div]

variable {ι : Type*} [Fintype ι]

/-- The logistic loss of the weights `w` on the example `(x, y)`, `y = ±1`. -/
noncomputable def loss (x : ι → ℝ) (y : ℝ) (w : ι → ℝ) : ℝ := softplus (-(y * ∑ i, w i * x i))

/-- **The logistic loss is convex in the weights.** -/
theorem convexOn_loss (x : ι → ℝ) (y : ℝ) : ConvexOn ℝ Set.univ (loss x y) := by
  let g : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => -(y * ∑ i, w i * x i)
      map_add' := fun v w => by simp only [Pi.add_apply, add_mul, sum_add_distrib]; ring
      map_smul' := fun c w => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← mul_sum]
        ring }
  exact convexOn_softplus.comp_linearMap g

/-- **The gradient of the logistic loss** is `-y σ(-y ⟨w, x⟩) x`. -/
theorem hasDerivAt_loss (x : ι → ℝ) (y : ℝ) (w v : ι → ℝ) :
    HasDerivAt (fun t => loss x y fun i => w i + t * v i)
      (-(y * sigmoid (-(y * ∑ i, w i * x i))) * ∑ i, v i * x i) 0 := by
  set c := -(y * ∑ i, w i * x i)
  set d := -(y * ∑ i, v i * x i) with hd
  have hfun : (fun t => loss x y fun i => w i + t * v i) = fun t => softplus (c + t * d) := by
    funext t
    simp only [loss, c, d]
    congr 1
    simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ => c + t * d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
  have hs : HasDerivAt softplus (sigmoid c) (c + 0 * d) := by
    simpa using hasDerivAt_softplus c
  exact (hs.comp (0 : ℝ) hlin).congr_deriv
    (show sigmoid c * d = -(y * sigmoid c) * ∑ i, v i * x i by rw [hd]; ring)

end Logistic
