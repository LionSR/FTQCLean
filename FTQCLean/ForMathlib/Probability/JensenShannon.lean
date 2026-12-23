/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# The Jensen–Shannon divergence

For probability vectors `p, q` on a finite set with midpoint `m = (p + q) / 2`,
`JS(p, q) = ½ KL(p ‖ m) + ½ KL(q ‖ m)`. Unlike relative entropy it is symmetric and always
finite; it is the objective of the original GAN (whose optimal discriminator turns the
minimax value into `2 JS - log 4`).

* `js_comm`: `JS(p, q) = JS(q, p)`;
* `kl_mid_le`: `KL(p ‖ m) ≤ log 2`, as `p / m ≤ 2`;
* `js_le_log_two`: `JS(p, q) ≤ log 2`;
* `kl_mid_nonneg`, `js_nonneg`: nonnegativity (Gibbs);
* `js_self`: `JS(p, p) = 0`.

## References

* J. Lin, *Divergence measures based on the Shannon entropy*, IEEE Trans. Inf. Theory 37
  (1991).
* I. Goodfellow et al., *Generative adversarial nets*, NeurIPS (2014), Theorem 1.
-/

open Finset Real

namespace JensenShannon

variable {α : Type*} [Fintype α]

/-- Relative entropy `∑ p log (p / q)`. -/
noncomputable def kl (p q : α → ℝ) : ℝ := ∑ x, p x * log (p x / q x)

/-- The midpoint. -/
noncomputable def mid (p q : α → ℝ) : α → ℝ := fun x => (p x + q x) / 2

/-- The Jensen–Shannon divergence. -/
noncomputable def js (p q : α → ℝ) : ℝ := (kl p (mid p q) + kl q (mid p q)) / 2

omit [Fintype α] in
theorem mid_comm (p q : α → ℝ) : mid p q = mid q p := by
  funext x; simp only [mid, add_comm]

theorem js_comm (p q : α → ℝ) : js p q = js q p := by
  rw [js, js, mid_comm, add_comm]

/-- `KL(p ‖ m) ≤ log 2`. -/
theorem kl_mid_le {p q : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hp1 : ∑ x, p x = 1) :
    kl p (mid p q) ≤ log 2 := by
  calc kl p (mid p q) ≤ ∑ x, p x * log 2 := by
        refine sum_le_sum fun x _ => ?_
        rcases (hp x).eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        · refine mul_le_mul_of_nonneg_left ?_ (hp x)
          have hm : 0 < mid p q x := by simp only [mid]; linarith [hq x]
          apply log_le_log (div_pos hpos hm)
          rw [div_le_iff₀ hm]
          simp only [mid]
          linarith [hq x]
    _ = log 2 := by rw [← sum_mul, hp1, one_mul]

theorem js_le_log_two {p q : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) : js p q ≤ log 2 := by
  have h1 := kl_mid_le hp hq hp1
  have h2 := kl_mid_le hq hp hq1
  rw [mid_comm] at h2
  rw [js]
  linarith

/-- Gibbs' inequality against the midpoint. -/
theorem kl_mid_nonneg {p q : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) : 0 ≤ kl p (mid p q) := by
  have hterm : ∀ x, p x - mid p q x ≤ p x * log (p x / mid p q x) := by
    intro x
    rcases (hp x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp only [mid, zero_mul, zero_sub]; linarith [hq x]
    · have hm : 0 < mid p q x := by simp only [mid]; linarith [hq x]
      have := log_le_sub_one_of_pos (div_pos hm hpos)
      have h2 : log (p x / mid p q x) = -log (mid p q x / p x) := by
        rw [← log_inv, inv_div]
      rw [h2]
      have h3 : p x * (mid p q x / p x - 1) = mid p q x - p x := by
        field_simp
      nlinarith
  have hsum : ∑ x, (p x - mid p q x) = 0 := by
    rw [sum_sub_distrib, hp1]
    simp only [mid]
    rw [← sum_div, sum_add_distrib, hp1, hq1]
    norm_num
  calc (0 : ℝ) = ∑ x, (p x - mid p q x) := hsum.symm
    _ ≤ kl p (mid p q) := sum_le_sum fun x _ => hterm x

theorem js_nonneg {p q : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) : 0 ≤ js p q := by
  have h1 := kl_mid_nonneg hp hq hp1 hq1
  have h2 := kl_mid_nonneg hq hp hq1 hp1
  rw [mid_comm] at h2
  rw [js]
  linarith

theorem js_self (p : α → ℝ) : js p p = 0 := by
  have : mid p p = p := by funext x; simp only [mid]; ring
  simp only [js, this, kl]
  have : ∀ x, p x * log (p x / p x) = 0 := by
    intro x
    by_cases h : p x = 0
    · simp [h]
    · rw [div_self h, log_one, mul_zero]
  simp only [this, sum_const_zero, add_zero, zero_div]

end JensenShannon
