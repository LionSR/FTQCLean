/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Hermite–Hadamard inequality

Let `f` be convex and continuous on `[a, b]`, `a < b`. Then

  `f((a+b)/2) ≤ (1/(b-a)) ∫_a^b f ≤ (f a + f b)/2`.

* `le_integral` (left half): `(b - a) f((a+b)/2) ≤ ∫_a^b f`; pair `x` with `a + b - x` and use
  midpoint convexity.
* `integral_le` (right half): `∫_a^b f ≤ (b - a)(f a + f b)/2`; `f` lies below its chord.

So for convex integrands the midpoint rule underestimates and the trapezoidal rule overestimates
the integral (compare `MidpointRule`).

## References

* J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. 58 (1893).
* C. P. Niculescu and L.-E. Persson, *Convex Functions and Their Applications*, Springer (2006),
  §1.9.
-/

open intervalIntegral Set

namespace HermiteHadamard

variable {f : ℝ → ℝ} {a b : ℝ}

/-- The chord bound `f x ≤ ((b - x) f a + (x - a) f b)/(b - a)` on `[a, b]`. -/
lemma le_chord (hf : ConvexOn ℝ (Icc a b) f) (hab : a < b) {x : ℝ} (hx : x ∈ Icc a b) :
    f x ≤ ((b - x) * f a + (x - a) * f b) / (b - a) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have h1 : (0 : ℝ) ≤ (b - x) / (b - a) := div_nonneg (by linarith [hx.2]) hba.le
  have h2 : (0 : ℝ) ≤ (x - a) / (b - a) := div_nonneg (by linarith [hx.1]) hba.le
  have h3 : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by field_simp; ring
  have h := hf.2 (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) h1 h2 h3
  have e : ((b - x) / (b - a)) • a + ((x - a) / (b - a)) • b = x := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e] at h
  simp only [smul_eq_mul] at h
  calc f x ≤ (b - x) / (b - a) * f a + (x - a) / (b - a) * f b := h
    _ = ((b - x) * f a + (x - a) * f b) / (b - a) := by ring

/-- **Hermite–Hadamard, right half**: `∫_a^b f ≤ (b - a)(f a + f b)/2`. -/
theorem integral_le (hf : ConvexOn ℝ (Icc a b) f) (hc : ContinuousOn f (Icc a b)) (hab : a < b) :
    ∫ x in a..b, f x ≤ (b - a) * (f a + f b) / 2 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hI : IntervalIntegrable f MeasureTheory.volume a b :=
    (hc.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
  have hchord : Continuous fun x => ((b - x) * f a + (x - a) * f b) / (b - a) := by fun_prop
  have hmono := integral_mono_on hab.le hI (hchord.intervalIntegrable a b)
    fun x hx => le_chord hf hab hx
  refine hmono.trans (le_of_eq ?_)
  have e : (fun x => ((b - x) * f a + (x - a) * f b) / (b - a)) =
      fun x => (f b - f a) / (b - a) * x + (b * f a - a * f b) / (b - a) := by
    funext x; field_simp; ring
  rw [e, integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    intervalIntegrable_const, integral_const_mul, integral_id,
    integral_const, smul_eq_mul]
  field_simp
  ring

/-- **Hermite–Hadamard, left half**: `(b - a) f((a+b)/2) ≤ ∫_a^b f`. -/
theorem le_integral (hf : ConvexOn ℝ (Icc a b) f) (hc : ContinuousOn f (Icc a b)) (hab : a < b) :
    (b - a) * f ((a + b) / 2) ≤ ∫ x in a..b, f x := by
  have hI : IntervalIntegrable f MeasureTheory.volume a b :=
    (hc.mono (by rw [uIcc_of_le hab.le])).intervalIntegrable
  have hrefl : ∫ x in a..b, f (a + b - x) = ∫ x in a..b, f x := by
    rw [integral_comp_sub_left (fun x => f x) (a + b)]
    congr 1 <;> ring
  have hIr : IntervalIntegrable (fun x => f (a + b - x)) MeasureTheory.volume a b := by
    have := hI.comp_sub_left (a + b)
    simpa [show a + b - b = a by ring, show a + b - a = b by ring] using this.symm
  have hmid : ∀ x ∈ Icc a b, f ((a + b) / 2) ≤ (f x + f (a + b - x)) / 2 := fun x hx => by
    have hx' : a + b - x ∈ Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h := hf.2 hx hx' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have e : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (a + b - x) = (a + b) / 2 := by
      simp only [smul_eq_mul]; ring
    rw [e] at h
    simp only [smul_eq_mul] at h
    linarith
  have hmono := integral_mono_on hab.le intervalIntegrable_const
    ((hI.add hIr).div_const 2) hmid
  rw [integral_const, smul_eq_mul, integral_div, integral_add hI hIr, hrefl] at hmono
  linarith

end HermiteHadamard
