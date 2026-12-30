/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Turning a family of Gaussian lower tails into a mean bound

A single tail event only gives the mean times its success probability.
Summing over many thresholds gives an additive correction proportional
to the Gaussian width, with no logarithmic loss. The underlying mass
need not be normalized.
-/

open Real MeasureTheory

namespace Finset

/-- Compare a discrete Gaussian tail with its integral on the positive axis. -/
theorem sum_exp_neg_sq_div_le {C : ℝ} (hc : 0 < C) (n : ℕ) :
    ∑ i ∈ range n, exp (-(((i + 1 : ℕ) : ℝ) ^ 2 / C)) ≤ √(π * C) / 2 := by
  let f := fun x : ℝ => exp (-C⁻¹ * x ^ 2)
  have ha : AntitoneOn f (Set.Icc 0 (0 + (n : ℝ))) := by
    intro x hx y _ hxy
    apply exp_le_exp.2
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx.1 hxy _)
      (Left.neg_nonpos_iff.2 (inv_nonneg.2 hc.le))
  have hi : IntegrableOn f (Set.Ioi 0) :=
    (integrable_exp_neg_mul_sq (inv_pos.2 hc)).integrableOn
  calc
    _ = ∑ i ∈ range n, f (0 + ((i + 1 : ℕ) : ℝ)) := by
      simp only [f, zero_add, div_eq_mul_inv, neg_mul, mul_comm C⁻¹]
    _ ≤ ∫ x in (0 : ℝ)..0 + n, f x := ha.sum_le_integral
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), f x := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
        (Filter.Eventually.of_forall fun _ h => h.1)
    _ = _ := by rw [show f = _ from rfl, integral_gaussian_Ioi, div_inv_eq_mul]

private theorem le_add_card_deficit (B D m w : ℕ) (hd : 0 < D) :
    B ≤ w + D * (m + 1 + #{i ∈ range B | w + D * (m + (i + 1)) ≤ B}) := by
  let J := (range B).filter fun i => w + D * (m + (i + 1)) ≤ B
  change B ≤ w + D * (m + 1 + J.card)
  by_contra! hn
  have h₁ := Nat.le_mul_of_pos_left (m + 1 + J.card) hd
  have h₂ : range (J.card + 1) ⊆ J := by
    intro i hi
    rw [mem_range] at hi
    exact mem_filter.2 ⟨mem_range.2 (by omega), le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left D
        (by omega : m + (i + 1) ≤ m + 1 + J.card)) _) hn.le⟩
  have := card_le_card h₂
  rw [card_range] at this
  omega

/-- A family of bounds on the mass below thresholds spaced by `D`
implies a mean bound with additive cost `D * (m + 1 + √(π * C)/2)`. -/
theorem mean_ge_of_gaussian_deficit {α : Type*} [Fintype α] {B D m : ℕ} {C : ℝ}
    {p : α → ℝ} {w : α → ℕ} (hp : ∀ x, 0 ≤ p x) (hd : 0 < D) (hc : 0 < C)
    (h : ∀ j : ℕ, exp ((j : ℝ) ^ 2 / C) *
      (∑ x with w x + D * (m + j) ≤ B, p x) ≤ ∑ x, p x) :
    (B : ℝ) * ∑ x, p x ≤
      (∑ x, p x * w x) + D * (m + 1 + √(π * C) / 2) * ∑ x, p x := by
  let J (x : α) := (range B).filter fun i => w x + D * (m + (i + 1)) ≤ B
  have hmass : ∑ x, p x * (J x).card ≤ √(π * C) / 2 * ∑ x, p x := by
    calc
      _ = ∑ i ∈ range B, ∑ x with w x + D * (m + (i + 1)) ≤ B, p x := by
        simp only [J, ← sum_boole, mul_sum, sum_filter, mul_ite, mul_one, mul_zero]
        exact sum_comm
      _ ≤ ∑ i ∈ range B, exp (-(((i + 1 : ℕ) : ℝ) ^ 2 / C)) * ∑ x, p x := by
        refine sum_le_sum fun i _ => ?_
        rw [exp_neg, le_inv_mul_iff₀ (exp_pos _)]
        exact h (i + 1)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_exp_neg_sq_div_le hc _) (sum_nonneg fun x _ => hp x)
  calc
    _ ≤ ∑ x, (p x * w x + (D * (m + 1)) * p x + D * (p x * (J x).card)) := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      have he : (B : ℝ) ≤ w x + D * (m + 1 + ((J x).card : ℝ)) := by
        exact_mod_cast le_add_card_deficit B D m (w x) hd
      linarith only [mul_le_mul_of_nonneg_right he (hp x)]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (α := ℝ) D)]

end Finset
