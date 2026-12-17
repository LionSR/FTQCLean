/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The Eneström–Kakeya theorem

Let `P(z) = ∑_{k ≤ n} aₖ zᵏ` with real coefficients.

* `one_sub_mul_sum` : `(1 - z) P(z) = a₀ + ∑_{k<n} (a_{k+1} - aₖ) z^{k+1} - aₙ z^{n+1}`;
* `norm_le_one` (**Eneström–Kakeya**): if `0 < a₀ ≤ a₁ ≤ ⋯ ≤ aₙ`, every root has `|z| ≤ 1`;
* `norm_le_of_ratio` : if all `aₖ > 0` and `aₖ ≤ R a_{k+1}`, every root has `|z| ≤ R`;
* `le_norm_of_ratio` : if all `aₖ > 0` and `ρ a_{k+1} ≤ aₖ`, every root has `ρ ≤ |z|`.

So the roots of a polynomial with positive coefficients lie in the annulus
`min aₖ/a_{k+1} ≤ |z| ≤ max aₖ/a_{k+1}`.
-/

open Finset

namespace EnestromKakeya

/-- The telescoped form of `(1 - z) P(z)`. -/
theorem one_sub_mul_sum (a : ℕ → ℝ) (z : ℂ) (n : ℕ) :
    (1 - z) * ∑ k ∈ range (n + 1), (a k : ℂ) * z ^ k =
      a 0 + ∑ k ∈ range n, ((a (k + 1) : ℂ) - a k) * z ^ (k + 1) - a n * z ^ (n + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ]
    ring

/-- Monotone coefficients dominate the constant term. -/
theorem le_of_mono {a : ℕ → ℝ} {n : ℕ} (hmono : ∀ k < n, a k ≤ a (k + 1)) :
    ∀ k ≤ n, a 0 ≤ a k := by
  intro k hk
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (ih (by omega)).trans (hmono k (by omega))

/-- **The Eneström–Kakeya theorem.** -/
theorem norm_le_one {a : ℕ → ℝ} {n : ℕ} (h0 : 0 < a 0) (hmono : ∀ k < n, a k ≤ a (k + 1))
    {z : ℂ} (hz : ∑ k ∈ range (n + 1), (a k : ℂ) * z ^ k = 0) : ‖z‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  set r := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have han : a 0 ≤ a n := le_of_mono hmono n le_rfl
  have key := one_sub_mul_sum a z n
  rw [hz, mul_zero] at key
  -- `aₙ z^{n+1} = a₀ + ∑ (a_{k+1} - aₖ) z^{k+1}`
  have heq : (a n : ℂ) * z ^ (n + 1) =
      a 0 + ∑ k ∈ range n, ((a (k + 1) : ℂ) - a k) * z ^ (k + 1) := by
    linear_combination key
  have hnorm := congrArg norm heq
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (h0.le.trans han)] at hnorm
  have hbound : ‖(a 0 : ℂ) + ∑ k ∈ range n, ((a (k + 1) : ℂ) - a k) * z ^ (k + 1)‖ ≤
      a 0 + (a n - a 0) * r ^ n := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg h0.le]
    have h1 : ‖∑ k ∈ range n, ((a (k + 1) : ℂ) - a k) * z ^ (k + 1)‖ ≤
        ∑ k ∈ range n, (a (k + 1) - a k) * r ^ n := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
      have hk' := mem_range.1 hk
      rw [norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 (hmono k hk'))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlt.le (by omega))
        (sub_nonneg.2 (hmono k hk'))
    rw [← sum_mul, sum_range_sub (fun k => a k)] at h1
    linarith
  have hrn : 1 ≤ r ^ n := one_le_pow₀ hlt.le
  have : a n * r ^ (n + 1) ≤ a n * r ^ n := by
    rw [hnorm]
    refine hbound.trans ?_
    nlinarith
  have hpos : 0 < a n := h0.trans_le han
  rw [pow_succ] at this
  have : a n * r ^ n * r ≤ a n * r ^ n * 1 := by linarith
  have := le_of_mul_le_mul_left this (by positivity)
  linarith

/-- If all `aₖ > 0` and `aₖ ≤ R a_{k+1}`, every root has `|z| ≤ R`. -/
theorem norm_le_of_ratio {a : ℕ → ℝ} {n : ℕ} {R : ℝ} (hR : 0 < R) (ha : ∀ k, 0 < a k)
    (hratio : ∀ k < n, a k ≤ R * a (k + 1)) {z : ℂ}
    (hz : ∑ k ∈ range (n + 1), (a k : ℂ) * z ^ k = 0) : ‖z‖ ≤ R := by
  set b : ℕ → ℝ := fun k => a k * R ^ k
  have hb0 : 0 < b 0 := by simp [b, ha 0]
  have hbm : ∀ k < n, b k ≤ b (k + 1) := by
    intro k hk
    simp only [b, pow_succ]
    have := hratio k hk
    have hRk : 0 < R ^ k := pow_pos hR k
    nlinarith
  have hw : ∑ k ∈ range (n + 1), (b k : ℂ) * (z / R) ^ k = 0 := by
    rw [← hz]
    refine sum_congr rfl fun k _ => ?_
    have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
    simp only [b, Complex.ofReal_mul, Complex.ofReal_pow, div_pow]
    field_simp
  have := norm_le_one hb0 hbm hw
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, div_le_one hR] at this
  exact this

/-- If all `aₖ > 0` and `ρ a_{k+1} ≤ aₖ`, every root has `ρ ≤ |z|`. -/
theorem le_norm_of_ratio {a : ℕ → ℝ} {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (ha : ∀ k, 0 < a k)
    (hratio : ∀ k < n, ρ * a (k + 1) ≤ a k) {z : ℂ}
    (hz : ∑ k ∈ range (n + 1), (a k : ℂ) * z ^ k = 0) : ρ ≤ ‖z‖ := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [sum_range_succ'] at hz
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, mul_zero, sum_const_zero, pow_zero, mul_one, zero_add] at hz
    exact (ha 0).ne' (Complex.ofReal_eq_zero.1 hz)
  -- reverse the coefficients: `c j = a (n - j)`, evaluated at `w = z⁻¹`
  set c : ℕ → ℝ := fun j => a (n - j)
  have hc : ∀ j < n, c j ≤ ρ⁻¹ * c (j + 1) := by
    intro j hj
    simp only [c]
    have := hratio (n - (j + 1)) (by omega)
    rw [show n - (j + 1) + 1 = n - j by omega] at this
    rw [le_inv_mul_iff₀ hρ]
    linarith
  have hw : ∑ j ∈ range (n + 1), (c j : ℂ) * z⁻¹ ^ j = 0 := by
    have h1 : ∑ j ∈ range (n + 1), (c j : ℂ) * z⁻¹ ^ j =
        z⁻¹ ^ n * ∑ k ∈ range (n + 1), (a k : ℂ) * z ^ k := by
      rw [← sum_range_reflect, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.1 hk
      simp only [c, show n + 1 - 1 - k = n - k by omega]
      rw [show n - (n - k) = k by omega]
      have hp : z⁻¹ ^ n = z⁻¹ ^ (n - k) * z⁻¹ ^ k := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hp, inv_pow z k]
      field_simp
    rw [h1, hz, mul_zero]
  have := norm_le_of_ratio (inv_pos.2 hρ) (fun j => ha _) hc hw
  rw [norm_inv] at this
  exact (inv_le_inv₀ (norm_pos_iff.2 hz0) hρ).1 this

end EnestromKakeya
