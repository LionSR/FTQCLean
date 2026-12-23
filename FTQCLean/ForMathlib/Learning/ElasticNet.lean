/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.Lasso

/-!
# The elastic net in the orthogonal design

With an orthonormal design the elastic net decouples into the scalar problems
`φ(z) = (z - y)² / 2 + t |z| + μ z² / 2`, `t, μ ≥ 0`.

* `ElasticNet.soft_div`: soft thresholding is positively homogeneous,
  `S_{t/c}(y/c) = S_t(y)/c`.
* `ElasticNet.enet_isMin` (**Zou–Hastie**): `z* = S_t(y) / (1 + μ)` minimizes `φ`, with
  quadratic growth `φ(z*) + (1 + μ)(z - z*)²/2 ≤ φ(z)`: lasso shrinkage followed by ridge
  shrinkage.
* `ElasticNet.enet_unique`: the minimizer is unique.
* `ElasticNet.enet_zero_iff`: `z* = 0` iff `|y| ≤ t`, so the ridge penalty does not change the
  selected support.
* `ElasticNet.ridge`: for `t = 0`, `z* = y / (1 + μ)`; `ElasticNet.lasso`: for `μ = 0`,
  `z* = S_t(y)`.
* `ElasticNet.enet_vec_isMin`: the coordinatewise solution minimizes the separable vector
  objective.

## References

* H. Zou, T. Hastie, *Regularization and variable selection via the elastic net*,
  J. R. Stat. Soc. B 67 (2005), 301–320.
-/

namespace ElasticNet

open Lasso Finset

/-- The scalar elastic-net objective. -/
noncomputable def φ (t μ y z : ℝ) : ℝ := (z - y) ^ 2 / 2 + t * |z| + μ * z ^ 2 / 2

/-- The elastic-net solution. -/
noncomputable def sol (t μ y : ℝ) : ℝ := soft t y / (1 + μ)

theorem soft_div {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) (y : ℝ) :
    soft (t / c) (y / c) = soft t y / c := by
  rcases lt_or_ge t y with h | h
  · rw [soft_of_gt h, soft_of_gt ((div_lt_div_iff_of_pos_right hc).2 h), sub_div]
  rcases lt_or_ge y (-t) with h' | h'
  · rw [soft_of_lt ht h', soft_of_lt (div_nonneg ht hc.le)
      (by rw [← neg_div]; exact (div_lt_div_iff_of_pos_right hc).2 h'), add_div]
  · rw [soft_of_abs_le (abs_le.2 ⟨h', h⟩), zero_div, soft_of_abs_le]
    rw [abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨h', h⟩) hc.le

/-- **The elastic-net solution**, with quadratic growth. -/
theorem enet_isMin {t μ : ℝ} (ht : 0 ≤ t) (hμ : 0 ≤ μ) (y z : ℝ) :
    φ t μ y (sol t μ y) + (1 + μ) * (z - sol t μ y) ^ 2 / 2 ≤ φ t μ y z := by
  have hc : 0 < 1 + μ := by linarith
  have h := soft_isMin (div_nonneg ht hc.le) (y / (1 + μ)) z
  rw [soft_div ht hc] at h
  set s := soft t y / (1 + μ)
  have key : ∀ w, φ t μ y w = (1 + μ) * ((w - y / (1 + μ)) ^ 2 / 2 + t / (1 + μ) * |w|) +
      (y ^ 2 / 2 - y ^ 2 / (2 * (1 + μ))) := by
    intro w
    unfold φ
    field_simp
    ring
  rw [sol, key, key]
  have := mul_le_mul_of_nonneg_left h hc.le
  nlinarith

/-- The minimizer is unique. -/
theorem enet_unique {t μ : ℝ} (ht : 0 ≤ t) (hμ : 0 ≤ μ) {y z : ℝ}
    (hz : φ t μ y z ≤ φ t μ y (sol t μ y)) : z = sol t μ y := by
  have h := enet_isMin ht hμ y z
  have : (1 + μ) * (z - sol t μ y) ^ 2 = 0 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + μ) (sq_nonneg (z - sol t μ y))]
  have h2 : (z - sol t μ y) ^ 2 = 0 :=
    (mul_eq_zero.1 this).resolve_left (by linarith)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

/-- **Support selection is that of the lasso.** -/
theorem enet_zero_iff {t μ : ℝ} (ht : 0 ≤ t) (hμ : 0 ≤ μ) (y : ℝ) :
    sol t μ y = 0 ↔ |y| ≤ t := by
  rw [sol, div_eq_zero_iff, soft_eq_zero_iff ht]
  constructor
  · rintro (h | h)
    · exact h
    · linarith
  · exact Or.inl

/-- Ridge regression is the case `t = 0`. -/
theorem ridge (μ y : ℝ) : sol 0 μ y = y / (1 + μ) := by
  rcases lt_or_ge 0 y with h | h
  · rw [sol, soft_of_gt h, sub_zero]
  rcases lt_or_ge y (-0) with h' | h'
  · rw [sol, soft_of_lt le_rfl h', add_zero]
  · have : y = 0 := by linarith [neg_zero (G := ℝ)]
    rw [sol, soft_of_abs_le (by rw [this, abs_zero]), this]

/-- The lasso is the case `μ = 0`. -/
theorem lasso (t y : ℝ) : sol t 0 y = soft t y := by
  rw [sol, add_zero, div_one]

/-- The solution shrinks towards zero: `|z*| ≤ |y|`. -/
theorem abs_sol_le {t μ : ℝ} (ht : 0 ≤ t) (hμ : 0 ≤ μ) (y : ℝ) : |sol t μ y| ≤ |y| := by
  have hc : 0 < 1 + μ := by linarith
  have hs : |soft t y| ≤ |y| := by
    rcases lt_or_ge t y with h | h
    · rw [soft_of_gt h, abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
    rcases lt_or_ge y (-t) with h' | h'
    · rw [soft_of_lt ht h', abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
    · rw [soft_of_abs_le (abs_le.2 ⟨h', h⟩), abs_zero]; exact abs_nonneg _
  rw [sol, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  nlinarith [abs_nonneg y]

/-- **The separable vector problem.** -/
theorem enet_vec_isMin {ι : Type*} [Fintype ι] {t μ : ℝ} (ht : 0 ≤ t) (hμ : 0 ≤ μ)
    (y z : ι → ℝ) :
    ∑ i, φ t μ (y i) (sol t μ (y i)) ≤ ∑ i, φ t μ (y i) (z i) :=
  sum_le_sum fun i _ => by
    have := enet_isMin ht hμ (y i) (z i)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + μ) (sq_nonneg (z i - sol t μ (y i)))]

end ElasticNet
