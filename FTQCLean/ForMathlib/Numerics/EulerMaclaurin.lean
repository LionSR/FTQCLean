/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The Euler–Maclaurin formula to second order

Let `f` be twice differentiable with continuous `f''`. On each unit interval `[k, k + 1]`,
two integrations by parts against the Bernoulli-type kernels
`P₁ (t) = t - 1/2` and `P₂ (t) = (t² - t + 1/6) / 2` (with `P₂' = P₁`, `P₂ 0 = P₂ 1 = 1/12`) give

`∫ₖ^{k+1} f = (f k + f (k+1)) / 2 - (f' (k+1) - f' k) / 12 + ∫ₖ^{k+1} P₂ (x - k) f'' x`.

Summing over `k < n`:

* `euler_maclaurin` : `∫₀ⁿ f = ∑ₖ (f k + f (k+1)) / 2 - (f' n - f' 0) / 12 + R`, with `R` the
  sum of the local remainders;
* `abs_P₂_le` : `|P₂ t| ≤ 1/12` on `[0, 1]`;
* `euler_maclaurin_error` : `|∫₀ⁿ f - T_n + (f' n - f' 0) / 12| ≤ (1/12) ∫₀ⁿ |f''|`, where
  `T_n` is the composite trapezoidal sum;
* `euler_maclaurin_error_of_bound` : with `|f''| ≤ M` the error is at most `n M / 12`.
-/

open intervalIntegral Finset

namespace EulerMaclaurin

/-- The second periodic Bernoulli kernel on `[0, 1]`: `P₂ t = (t² - t + 1/6) / 2`. -/
noncomputable def P₂ (t : ℝ) : ℝ := (t ^ 2 - t + 1 / 6) / 2

/-- `|P₂ t| ≤ 1/12` on `[0, 1]` (its range there is `[-1/24, 1/12]`). -/
theorem abs_P₂_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : |P₂ t| ≤ 1 / 12 := by
  unfold P₂
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (t - 1 / 2)]

variable {f f' f'' : ℝ → ℝ}

/-- One integration by parts: the trapezoidal rule with the `P₁` remainder. -/
theorem integral_eq_trapezoid_sub (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f')
    (k : ℝ) :
    ∫ x in k..k + 1, f x =
      (f k + f (k + 1)) / 2 - ∫ x in k..k + 1, (x - k - 1 / 2) * f' x := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have h := integral_mul_deriv_eq_deriv_mul (a := k) (b := k + 1)
    (u := fun x => x - k - 1 / 2) (u' := fun _ => 1) (v := f) (v' := f')
    (fun x _ => ((hasDerivAt_id x).sub_const k).sub_const (1 / 2)) (fun x _ => hf x)
    intervalIntegrable_const (hf'.intervalIntegrable _ _)
  simp only [one_mul] at h
  rw [h]
  ring

/-- The second integration by parts: the `P₁` remainder in terms of `f''`. -/
theorem integral_P₁_eq (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'') (k : ℝ) :
    ∫ x in k..k + 1, (x - k - 1 / 2) * f' x =
      (f' (k + 1) - f' k) / 12 - ∫ x in k..k + 1, P₂ (x - k) * f'' x := by
  have hfc : Continuous f' := continuous_iff_continuousAt.2 fun x => (hf' x).continuousAt
  have hP : ∀ x, HasDerivAt (fun x => P₂ (x - k)) (x - k - 1 / 2) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x - k) 1 x := (hasDerivAt_id' x).sub_const k
    have := ((h1.fun_pow 2).sub h1).add_const (1 / 6) |>.div_const 2
    unfold P₂
    convert this using 1
    simp only [Nat.cast_ofNat]
    ring
  have h := integral_mul_deriv_eq_deriv_mul (a := k) (b := k + 1)
    (u := fun x => P₂ (x - k)) (u' := fun x => x - k - 1 / 2) (v := f') (v' := f'')
    (fun x _ => hP x) (fun x _ => hf' x)
    ((by fun_prop : Continuous fun x : ℝ => x - k - 1 / 2).intervalIntegrable _ _)
    (hf''.intervalIntegrable _ _)
  have e1 : P₂ (k + 1 - k) = 1 / 12 := by unfold P₂; ring
  have e0 : P₂ (k - k) = 1 / 12 := by unfold P₂; ring
  rw [e1, e0] at h
  linarith

/-- The local second-order Euler–Maclaurin identity on `[k, k + 1]`. -/
theorem local_formula (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : Continuous f'') (k : ℝ) :
    ∫ x in k..k + 1, f x = (f k + f (k + 1)) / 2 - (f' (k + 1) - f' k) / 12 +
      ∫ x in k..k + 1, P₂ (x - k) * f'' x := by
  have hfc : Continuous f' := continuous_iff_continuousAt.2 fun x => (hf' x).continuousAt
  rw [integral_eq_trapezoid_sub hf hfc, integral_P₁_eq hf' hf'']
  ring

/-- **The Euler–Maclaurin formula** to second order on `[0, n]`. -/
theorem euler_maclaurin (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : Continuous f'') (n : ℕ) :
    ∫ x in (0 : ℝ)..n, f x = ∑ k ∈ range n, (f k + f (k + 1)) / 2 - (f' n - f' 0) / 12 +
      ∑ k ∈ range n, ∫ x in (k : ℝ)..k + 1, P₂ (x - k) * f'' x := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hsplit := sum_integral_adjacent_intervals (f := f) (μ := MeasureTheory.volume)
    (a := fun k : ℕ => (k : ℝ)) (n := n) fun k _ => hfc.intervalIntegrable _ _
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hsplit
  rw [← hsplit]
  simp_rw [local_formula hf hf' hf'']
  rw [sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_div]
  have ht : ∑ k ∈ range n, (f' ((k : ℝ) + 1) - f' k) = f' n - f' 0 := by
    have := sum_range_sub (fun k : ℕ => f' k) n
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using this
  rw [ht]

/-- The local remainder is at most `(1/12) ∫ |f''|`. -/
theorem abs_local_remainder_le (hf'' : Continuous f'') (k : ℝ) :
    |∫ x in k..k + 1, P₂ (x - k) * f'' x| ≤ 1 / 12 * ∫ x in k..k + 1, |f'' x| := by
  have hk : k ≤ k + 1 := by linarith
  refine (abs_integral_le_integral_abs hk).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_on hk ?_ ?_ fun x hx => ?_
  · exact ((by unfold P₂; fun_prop : Continuous fun x => P₂ (x - k)).mul hf'').abs
      |>.intervalIntegrable _ _
  · exact (continuous_const.mul hf''.abs).intervalIntegrable _ _
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_P₂_le (by linarith [hx.1]) (by linarith [hx.2]))
      (abs_nonneg _)

/-- **Euler–Maclaurin error bound**: the corrected composite trapezoidal rule satisfies
`|∫₀ⁿ f - T_n + (f' n - f' 0) / 12| ≤ (1/12) ∫₀ⁿ |f''|`. -/
theorem euler_maclaurin_error (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'') (n : ℕ) :
    |(∫ x in (0 : ℝ)..n, f x) - ∑ k ∈ range n, (f k + f (k + 1)) / 2 + (f' n - f' 0) / 12| ≤
      1 / 12 * ∫ x in (0 : ℝ)..n, |f'' x| := by
  rw [euler_maclaurin hf hf' hf'' n]
  have hsplit := sum_integral_adjacent_intervals (f := fun x => |f'' x|)
    (μ := MeasureTheory.volume) (a := fun k : ℕ => (k : ℝ)) (n := n)
    fun k _ => hf''.abs.intervalIntegrable _ _
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hsplit
  rw [← hsplit, mul_sum]
  have : ∑ k ∈ range n, (f (k : ℝ) + f ((k : ℝ) + 1)) / 2 - (f' n - f' 0) / 12 +
      (∑ k ∈ range n, ∫ x in (k : ℝ)..k + 1, P₂ (x - k) * f'' x) -
      ∑ k ∈ range n, (f (k : ℝ) + f ((k : ℝ) + 1)) / 2 + (f' n - f' 0) / 12 =
      ∑ k ∈ range n, ∫ x in (k : ℝ)..k + 1, P₂ (x - k) * f'' x := by ring
  rw [this]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => abs_local_remainder_le hf'' k)

/-- With `|f''| ≤ M`, the corrected trapezoidal rule on `[0, n]` errs by at most `n M / 12`. -/
theorem euler_maclaurin_error_of_bound (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hf'' : Continuous f'') {M : ℝ}
    (hM : ∀ x, |f'' x| ≤ M) (n : ℕ) :
    |(∫ x in (0 : ℝ)..n, f x) - ∑ k ∈ range n, (f k + f (k + 1)) / 2 + (f' n - f' 0) / 12| ≤
      n * M / 12 := by
  refine (euler_maclaurin_error hf hf' hf'' n).trans ?_
  have h := integral_mono_on (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    (hf''.abs.intervalIntegrable _ _) (intervalIntegrable_const (μ := MeasureTheory.volume))
    fun x _ => hM x
  rw [integral_const, smul_eq_mul, sub_zero] at h
  linarith

end EulerMaclaurin
