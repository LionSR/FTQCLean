/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Bhatia–Davis and Grüss inequalities

Let `w` be a probability vector on a finite set `s` and write `E h = ∑ wᵢ hᵢ`,
`Var f = E f² - (E f)²`, `Cov(f, g) = E (f g) - E f E g`.

* `bhatia_davis`: if `m ≤ f ≤ M` on `s` then `Var f ≤ (M - E f)(E f - m)`;
* `popoviciu`: hence `Var f ≤ (M - m)² / 4`;
* `cov_sq_le`: `Cov(f, g)² ≤ Var f · Var g` (Cauchy–Schwarz);
* `gruss` (**Grüss's inequality**): if moreover `φ ≤ g ≤ Φ` then
  `|E (f g) - E f E g| ≤ (M - m)(Φ - φ) / 4`.

The constant `1/4` is attained by two-point distributions. In learning theory these bound the
covariance of bounded losses; in numerical analysis they give a priori error bounds for
product quadrature.

## References

* G. Grüss, *Über das Maximum des absoluten Betrages von
  `(1/(b-a)) ∫ f g - (1/(b-a)²) ∫ f ∫ g`*, Math. Z. 39 (1935).
* R. Bhatia and C. Davis, *A better bound on the variance*, Amer. Math. Monthly 107 (2000).
-/

open Finset

namespace Gruss

variable {ι : Type*} (s : Finset ι) (w : ι → ℝ)

/-- Expectation. -/
def E (h : ι → ℝ) : ℝ := ∑ i ∈ s, w i * h i

/-- Variance. -/
def Var (f : ι → ℝ) : ℝ := E s w (fun i => f i ^ 2) - E s w f ^ 2

/-- Covariance. -/
def Cov (f g : ι → ℝ) : ℝ := E s w (fun i => f i * g i) - E s w f * E s w g

variable {s w} (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
include hw1

lemma E_const (c : ℝ) : E s w (fun _ => c) = c := by
  simp only [E, ← sum_mul, hw1, one_mul]

/-- Centred form of the covariance. -/
lemma cov_eq (f g : ι → ℝ) :
    Cov s w f g = ∑ i ∈ s, w i * ((f i - E s w f) * (g i - E s w g)) := by
  have h : ∀ i ∈ s, w i * ((f i - E s w f) * (g i - E s w g)) =
      w i * (f i * g i) - E s w g * (w i * f i) - E s w f * (w i * g i) +
        E s w f * E s w g * w i := fun i _ => by ring
  rw [sum_congr rfl h, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, hw1]
  simp only [Cov, E]
  ring

lemma var_eq (f : ι → ℝ) : Var s w f = ∑ i ∈ s, w i * (f i - E s w f) ^ 2 := by
  have h := cov_eq hw1 f f
  simp only [Cov, Var] at h ⊢
  rw [show (fun i => f i ^ 2) = fun i => f i * f i by funext i; ring, ← sq] at *
  rw [h]
  exact sum_congr rfl fun i _ => by ring

include hw in
/-- **Bhatia–Davis**: `Var f ≤ (M - E f)(E f - m)`. -/
theorem bhatia_davis {f : ι → ℝ} {m M : ℝ} (hf : ∀ i ∈ s, m ≤ f i ∧ f i ≤ M) :
    Var s w f ≤ (M - E s w f) * (E s w f - m) := by
  have h : 0 ≤ ∑ i ∈ s, w i * ((M - f i) * (f i - m)) :=
    sum_nonneg fun i hi => mul_nonneg (hw i hi)
      (mul_nonneg (by linarith [(hf i hi).2]) (by linarith [(hf i hi).1]))
  have e : ∑ i ∈ s, w i * ((M - f i) * (f i - m)) =
      (M + m) * E s w f - E s w (fun i => f i ^ 2) - M * m := by
    have : ∀ i ∈ s, w i * ((M - f i) * (f i - m)) =
        (M + m) * (w i * f i) - w i * f i ^ 2 - M * m * w i := fun i _ => by ring
    rw [sum_congr rfl this, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hw1]
    simp only [E]; ring
  rw [e] at h
  simp only [Var]
  nlinarith

include hw in
/-- **Popoviciu**: `Var f ≤ (M - m)²/4`. -/
theorem popoviciu {f : ι → ℝ} {m M : ℝ} (hf : ∀ i ∈ s, m ≤ f i ∧ f i ≤ M) :
    Var s w f ≤ (M - m) ^ 2 / 4 := by
  have h := bhatia_davis hw hw1 hf
  nlinarith [sq_nonneg (M + m - 2 * E s w f)]

include hw in
/-- **Cauchy–Schwarz**: `Cov(f, g)² ≤ Var f · Var g`. -/
theorem cov_sq_le (f g : ι → ℝ) : Cov s w f g ^ 2 ≤ Var s w f * Var s w g := by
  rw [cov_eq hw1, var_eq hw1, var_eq hw1]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) fun i _ => le_of_eq ?_
  ring

include hw in
/-- **Grüss's inequality**: `|E(fg) - E f E g| ≤ (M - m)(Φ - φ)/4`. -/
theorem gruss {f g : ι → ℝ} {m M φ Φ : ℝ} (hf : ∀ i ∈ s, m ≤ f i ∧ f i ≤ M)
    (hg : ∀ i ∈ s, φ ≤ g i ∧ g i ≤ Φ) (hmM : m ≤ M) (hφΦ : φ ≤ Φ) :
    |Cov s w f g| ≤ (M - m) * (Φ - φ) / 4 := by
  have h1 := cov_sq_le hw hw1 f g
  have h2 := popoviciu hw hw1 hf
  have h3 := popoviciu hw hw1 hg
  have hvf : 0 ≤ Var s w f := by
    rw [var_eq hw1]
    exact sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hvg : 0 ≤ Var s w g := by
    rw [var_eq hw1]
    exact sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hK : 0 ≤ (M - m) * (Φ - φ) / 4 := by
    have := mul_nonneg (sub_nonneg.2 hmM) (sub_nonneg.2 hφΦ); linarith
  rw [← sq_le_sq₀ (abs_nonneg _) hK, sq_abs]
  calc Cov s w f g ^ 2 ≤ Var s w f * Var s w g := h1
    _ ≤ (M - m) ^ 2 / 4 * ((Φ - φ) ^ 2 / 4) := mul_le_mul h2 h3 hvg (by positivity)
    _ = ((M - m) * (Φ - φ) / 4) ^ 2 := by ring

end Gruss
