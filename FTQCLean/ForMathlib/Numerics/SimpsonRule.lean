/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Numerics.MidpointRule

/-!
# Simpson's rule

Let `f` be four times differentiable on `ℝ` with `|f⁽⁴⁾| ≤ ζ`.

* `simpson_error_le`: for `a ≤ b`,
  `|∫_a^b f - (b - a)/6 (f(a) + 4 f((a + b)/2) + f(b))| ≤ ζ (b - a)⁵ / 2880`.
* `composite_simpson_error_le`: with `N` panels of width `h = (b - a)/N` the error is at most
  `ζ (b - a)⁵ / (2880 N⁴)`.

**Proof.** With `c = (a + b)/2` put
`φ(t) = ∫_{c-t}^{c+t} f - t/3 (f(c - t) + 4 f(c) + f(c + t))`. Then `φ(0) = φ'(0) = φ''(0) = 0`
and `φ'''(t) = -t/3 (f'''(c + t) - f'''(c - t))`, so `|φ'''(t)| ≤ 2 ζ t² / 3`. Integrating three
times from `0` (`MidpointRule.abs_le_of_deriv`) gives `|φ(t)| ≤ ζ t⁵ / 90`; take
`t = (b - a)/2`.

## References

* P. J. Davis and P. Rabinowitz, *Methods of Numerical Integration*, 2nd ed., Academic Press
  (1984), §2.2.
-/

open Set intervalIntegral MidpointRule

namespace SimpsonRule

lemma hasDerivAt_add_left {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (c x : ℝ) :
    HasDerivAt (fun t => g (c + t)) (g' (c + x)) x := by
  convert (hg (c + x)).comp x ((hasDerivAt_id x).const_add c) using 1
  · rfl
  · ring

lemma hasDerivAt_sub_left {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (c x : ℝ) :
    HasDerivAt (fun t => g (c - t)) (-g' (c - x)) x := by
  convert (hg (c - x)).comp x ((hasDerivAt_id x).const_sub c) using 1
  · rfl
  · ring

variable {f f₁ f₂ f₃ f₄ : ℝ → ℝ} (h₀ : ∀ x, HasDerivAt f (f₁ x) x)
  (h₁ : ∀ x, HasDerivAt f₁ (f₂ x) x) (h₂ : ∀ x, HasDerivAt f₂ (f₃ x) x)
  (h₃ : ∀ x, HasDerivAt f₃ (f₄ x) x) {ζ : ℝ} (hζ : ∀ x, |f₄ x| ≤ ζ)

include h₀ h₁ h₂ h₃ hζ in
/-- **Simpson's rule**: `|∫_a^b f - (b - a)/6 (f a + 4 f c + f b)| ≤ ζ (b - a)⁵ / 2880`. -/
theorem simpson_error_le {a b : ℝ} (hab : a ≤ b) :
    |(∫ x in a..b, f x) - (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b)| ≤
      ζ * (b - a) ^ 5 / 2880 := by
  set c := (a + b) / 2
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (h₀ x).continuousAt
  -- level 3
  have d3 : ∀ x, HasDerivAt (fun t => f₃ (c + t) - f₃ (c - t)) (f₄ (c + x) + f₄ (c - x)) x :=
    fun x => ((hasDerivAt_add_left h₃ c x).sub (hasDerivAt_sub_left h₃ c x)).congr_deriv
      (by ring)
  have b3 : ∀ t, 0 ≤ t → |f₃ (c + t) - f₃ (c - t)| ≤ 2 * ζ * t := fun t ht => by
    have := abs_le_of_deriv d3 (c := 2 * ζ) (n := 0) (by simp) (fun s _ => by
      rw [pow_zero, mul_one, two_mul]
      exact (abs_add_le _ _).trans (add_le_add (hζ _) (hζ _))) ht
    simpa using this
  -- level 2
  have d2 : ∀ x, HasDerivAt
      (fun t => (f₁ (c + t) - f₁ (c - t)) / 3 - t / 3 * (f₂ (c + t) + f₂ (c - t)))
      (-(x / 3) * (f₃ (c + x) - f₃ (c - x))) x := fun x => by
    have hA := ((hasDerivAt_add_left h₁ c x).sub (hasDerivAt_sub_left h₁ c x)).div_const 3
    have hB := ((hasDerivAt_id x).div_const 3).mul
      ((hasDerivAt_add_left h₂ c x).add (hasDerivAt_sub_left h₂ c x))
    exact (hA.sub hB).congr_deriv (by simp only [id_eq, Pi.add_apply]; ring)
  have b2 : ∀ t, 0 ≤ t →
      |(f₁ (c + t) - f₁ (c - t)) / 3 - t / 3 * (f₂ (c + t) + f₂ (c - t))| ≤
        2 * ζ / 9 * t ^ 3 := fun t ht => by
    have := abs_le_of_deriv d2 (c := 2 * ζ / 3) (n := 2) (by simp) (fun s hs => by
      rw [abs_mul, abs_neg, abs_div, abs_of_nonneg hs, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have := b3 s hs
      have hs3 : 0 ≤ s / 3 := by positivity
      calc s / 3 * |f₃ (c + s) - f₃ (c - s)| ≤ s / 3 * (2 * ζ * s) :=
            mul_le_mul_of_nonneg_left this hs3
        _ = 2 * ζ / 3 * s ^ 2 := by ring) ht
    convert this using 1
    push_cast; ring
  -- level 1
  have d1 : ∀ x, HasDerivAt
      (fun t => 2 / 3 * (f (c + t) + f (c - t)) - 4 / 3 * f c - t / 3 * (f₁ (c + t) - f₁ (c - t)))
      ((f₁ (c + x) - f₁ (c - x)) / 3 - x / 3 * (f₂ (c + x) + f₂ (c - x))) x := fun x => by
    have hA := ((hasDerivAt_add_left h₀ c x).add (hasDerivAt_sub_left h₀ c x)).const_mul (2 / 3)
    have hB := ((hasDerivAt_id x).div_const 3).mul
      ((hasDerivAt_add_left h₁ c x).sub (hasDerivAt_sub_left h₁ c x))
    exact ((hA.sub_const (4 / 3 * f c)).sub hB).congr_deriv
      (by simp only [id_eq, Pi.sub_apply]; ring)
  have b1 : ∀ t, 0 ≤ t → |2 / 3 * (f (c + t) + f (c - t)) - 4 / 3 * f c -
      t / 3 * (f₁ (c + t) - f₁ (c - t))| ≤ ζ / 18 * t ^ 4 := fun t ht => by
    have := abs_le_of_deriv d1 (c := 2 * ζ / 9) (n := 3)
      (by simp only [add_zero, sub_zero, zero_div, zero_mul]; ring) (fun s hs => b2 s hs) ht
    convert this using 1
    push_cast; ring
  -- level 0
  have d0 : ∀ x, HasDerivAt
      (fun t => (∫ y in (c - t)..(c + t), f y) - t / 3 * (f (c - t) + 4 * f c + f (c + t)))
      (2 / 3 * (f (c + x) + f (c - x)) - 4 / 3 * f c - x / 3 * (f₁ (c + x) - f₁ (c - x))) x :=
    fun x => by
      have hI : ∀ t, (∫ y in (c - t)..(c + t), f y) =
          (∫ y in c..(c + t), f y) - ∫ y in c..(c - t), f y := fun t => by
        rw [integral_interval_sub_left (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)]
      simp_rw [hI]
      have hA := ((hfc.integral_hasStrictDerivAt c (c + x)).hasDerivAt).comp x
        ((hasDerivAt_id x).const_add c)
      have hB := ((hfc.integral_hasStrictDerivAt c (c - x)).hasDerivAt).comp x
        ((hasDerivAt_id x).const_sub c)
      have hC := ((hasDerivAt_id x).div_const 3).mul
        (((hasDerivAt_sub_left h₀ c x).add_const (4 * f c)).add (hasDerivAt_add_left h₀ c x))
      exact ((hA.sub hB).sub hC).congr_deriv
        (by simp only [id_eq, mul_one, mul_neg, Pi.add_apply]; ring)
  have b0 := abs_le_of_deriv d0 (c := ζ / 18) (n := 4) (by simp) (fun s hs => b1 s hs)
    (t := (b - a) / 2) (by linarith)
  have e1 : c - (b - a) / 2 = a := by ring
  have e2 : c + (b - a) / 2 = b := by ring
  rw [e1, e2] at b0
  convert b0 using 2
  · ring
  · push_cast; ring

include h₀ h₁ h₂ h₃ hζ in
/-- **Composite Simpson's rule** with `N` panels: error at most `ζ (b - a)⁵ / (2880 N⁴)`. -/
theorem composite_simpson_error_le {a b : ℝ} (hab : a ≤ b) {N : ℕ} (hN : 0 < N) :
    |(∫ x in a..b, f x) - (b - a) / N / 6 * ∑ k ∈ Finset.range N,
      (f (a + k * ((b - a) / N)) + 4 * f (a + (k + 1 / 2) * ((b - a) / N)) +
        f (a + (k + 1) * ((b - a) / N)))| ≤ ζ * (b - a) ^ 5 / (2880 * N ^ 4) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (h₀ x).continuousAt
  set h := (b - a) / N
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 ≤ h := div_nonneg (by linarith) hNr.le
  set x : ℕ → ℝ := fun k => a + k * h
  have hx0 : x 0 = a := by simp [x]
  have hxN : x N = b := by simp only [x, h]; field_simp; ring
  have hint := sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (f := f) (a := x)
    (n := N) fun k _ => hfc.intervalIntegrable _ _
  rw [hx0, hxN] at hint
  rw [← hint, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hk : ∀ k ∈ Finset.range N, |(∫ y in x k..x (k + 1), f y) - h / 6 *
      (f (x k) + 4 * f (a + (k + 1 / 2) * h) + f (x (k + 1)))| ≤
      ζ * h ^ 5 / 2880 := fun k _ => by
    have hle : x k ≤ x (k + 1) := by simp only [x]; push_cast; nlinarith
    have := simpson_error_le h₀ h₁ h₂ h₃ hζ hle
    have e1 : x (k + 1) - x k = h := by simp only [x]; push_cast; ring
    have e2 : (x k + x (k + 1)) / 2 = a + (k + 1 / 2) * h := by simp only [x]; push_cast; ring
    rwa [e1, e2] at this
  refine (Finset.sum_le_sum fun k hk' => ?_).trans_eq (b := ∑ _k ∈ Finset.range N,
    ζ * h ^ 5 / 2880) ?_
  · convert hk k hk' using 4
    simp only [x]; push_cast; ring_nf
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [h]
    field_simp

end SimpsonRule
