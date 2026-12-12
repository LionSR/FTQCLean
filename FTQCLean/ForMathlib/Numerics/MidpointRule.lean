/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# The midpoint rule

Let `f` be twice differentiable on `ℝ` with `|f''| ≤ ζ`.

* `midpoint_error_le`: for `a ≤ b`,
  `|∫_a^b f - (b - a) f((a + b)/2)| ≤ ζ (b - a)³ / 24`.
* `composite_midpoint_error_le`: with `N` panels of width `h = (b - a)/N` and midpoints
  `a + (k + ½) h`, the error is at most `ζ (b - a)³ / (24 N²)`.

**Proof.** With `c = (a + b)/2` put `φ(t) = ∫_{c-t}^{c+t} f - 2 t f(c)`. Then `φ(0) = 0`,
`φ'(t) = f(c + t) + f(c - t) - 2 f(c)`, `φ'(0) = 0`, and `φ''(t) = f'(c + t) - f'(c - t)`, whose
derivative `f''(c + t) + f''(c - t)` is bounded by `2 ζ`. Three applications of the
mean value inequality give `|φ''(t)| ≤ 2 ζ t`, `|φ'(t)| ≤ ζ t²` and `|φ(t)| ≤ ζ t³ / 3`; take
`t = (b - a)/2`.

Compare the trapezoidal rule (`Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule`),
whose error constant is `1/12`, twice as large.

## References

* P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press
  (1984), §2.6.
-/

open Set Finset intervalIntegral

namespace MidpointRule

/-- Integrating a bound on the derivative from `0`. -/
lemma abs_le_of_deriv {φ φ' : ℝ → ℝ} (h : ∀ x, HasDerivAt φ (φ' x) x) (h0 : φ 0 = 0) {c : ℝ}
    {n : ℕ} (hb : ∀ t, 0 ≤ t → |φ' t| ≤ c * t ^ n) {t : ℝ} (ht : 0 ≤ t) :
    |φ t| ≤ c / (n + 1) * t ^ (n + 1) := by
  have hB (x : ℝ) : HasDerivAt (fun y ↦ c / (n + 1) * y ^ (n + 1)) (c * x ^ n) x := by
    have := (hasDerivAt_pow (n + 1) x).const_mul (c / (n + 1))
    convert this using 1
    simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
    field_simp
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t) (f := φ)
    (fun x _ => (h x).continuousAt.continuousWithinAt) (fun x _ => (h x).hasDerivWithinAt)
    (by simp [h0]) hB (fun x hx => hb x hx.1) ⟨ht, le_rfl⟩
  simpa [Real.norm_eq_abs] using this

variable {f f' f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
  {ζ : ℝ} (hζ : ∀ x, |f'' x| ≤ ζ)

include hf hf' hζ in
/-- **Midpoint rule**: `|∫_a^b f - (b - a) f((a + b)/2)| ≤ ζ (b - a)³ / 24`. -/
theorem midpoint_error_le {a b : ℝ} (hab : a ≤ b) :
    |(∫ x in a..b, f x) - (b - a) * f ((a + b) / 2)| ≤ ζ * (b - a) ^ 3 / 24 := by
  set c := (a + b) / 2
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  -- second-level function
  have h2 : ∀ x, HasDerivAt (fun t => f' (c + t) - f' (c - t)) (f'' (c + x) + f'' (c - x)) x :=
    fun x => by
      have h1 := (hf' (c + x)).comp x ((hasDerivAt_id x).const_add c)
      have h2 := (hf' (c - x)).comp x ((hasDerivAt_id x).const_sub c)
      exact (h1.sub h2).congr_deriv (by ring)
  have b2 : ∀ t, 0 ≤ t → |f' (c + t) - f' (c - t)| ≤ 2 * ζ * t := fun t ht => by
    have := abs_le_of_deriv h2 (c := 2 * ζ) (n := 0) (by simp) (fun s _ => by
      rw [pow_zero, mul_one, two_mul]
      exact (abs_add_le _ _).trans (add_le_add (hζ _) (hζ _))) ht
    simpa using this
  -- first-level function
  have h1 : ∀ x, HasDerivAt (fun t => f (c + t) + f (c - t) - 2 * f c)
      (f' (c + x) - f' (c - x)) x := fun x => by
    have h1 := (hf (c + x)).comp x ((hasDerivAt_id x).const_add c)
    have h2 := (hf (c - x)).comp x ((hasDerivAt_id x).const_sub c)
    exact ((h1.add h2).sub_const (2 * f c)).congr_deriv (by ring)
  have b1 : ∀ t, 0 ≤ t → |f (c + t) + f (c - t) - 2 * f c| ≤ ζ * t ^ 2 := fun t ht => by
    have := abs_le_of_deriv h1 (c := 2 * ζ) (n := 1) (by simp only [add_zero, sub_zero]; ring)
      (fun s hs => by simpa using b2 s hs) ht
    convert this using 1
    push_cast; ring
  -- zeroth-level function
  have h0 : ∀ x, HasDerivAt (fun t => (∫ y in (c - t)..(c + t), f y) - 2 * t * f c)
      (f (c + x) + f (c - x) - 2 * f c) x := fun x => by
    have hI : ∀ t, (∫ y in (c - t)..(c + t), f y) =
        (∫ y in c..(c + t), f y) - ∫ y in c..(c - t), f y := fun t => by
      rw [integral_interval_sub_left (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)]
    simp_rw [hI]
    have hA := ((hfc.integral_hasStrictDerivAt c (c + x)).hasDerivAt).comp x
      ((hasDerivAt_id x).const_add c)
    have hB := ((hfc.integral_hasStrictDerivAt c (c - x)).hasDerivAt).comp x
      ((hasDerivAt_id x).const_sub c)
    have hC := ((hasDerivAt_id x).const_mul (2 : ℝ)).mul_const (f c)
    exact ((hA.sub hB).sub hC).congr_deriv (by simp)
  have b0 := abs_le_of_deriv h0 (c := ζ) (n := 2) (by simp) (fun s hs => b1 s hs)
    (t := (b - a) / 2) (by linarith)
  have e1 : c - (b - a) / 2 = a := by ring
  have e2 : c + (b - a) / 2 = b := by ring
  rw [e1, e2] at b0
  convert b0 using 2
  · ring
  · push_cast; ring

include hf hf' hζ in
/-- **Composite midpoint rule**: with `N` panels the error is at most `ζ (b - a)³ / (24 N²)`. -/
theorem composite_midpoint_error_le {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N) :
    |(∫ x in a..b, f x) - (b - a) / N * ∑ k ∈ range N, f (a + (k + 1 / 2) * ((b - a) / N))| ≤
      ζ * (b - a) ^ 3 / (24 * N ^ 2) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  set h := (b - a) / N
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 ≤ h := div_nonneg (by linarith) hNr.le
  set x : ℕ → ℝ := fun k => a + k * h
  have hx0 : x 0 = a := by simp [x]
  have hxN : x N = b := by simp only [x, h]; field_simp; ring
  have hint := sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (f := f) (a := x)
    (n := N) fun k _ => hfc.intervalIntegrable _ _
  rw [hx0, hxN] at hint
  rw [← hint, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hk : ∀ k ∈ range N, |(∫ y in x k..x (k + 1), f y) - h * f (a + (k + 1 / 2) * h)| ≤
      ζ * h ^ 3 / 24 := fun k _ => by
    have hle : x k ≤ x (k + 1) := by simp only [x]; push_cast; nlinarith
    have := midpoint_error_le hf hf' hζ hle
    have e1 : x (k + 1) - x k = h := by simp only [x]; push_cast; ring
    have e2 : (x k + x (k + 1)) / 2 = a + (k + 1 / 2) * h := by simp only [x]; push_cast; ring
    rwa [e1, e2] at this
  refine (sum_le_sum hk).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  simp only [h]
  field_simp

end MidpointRule
