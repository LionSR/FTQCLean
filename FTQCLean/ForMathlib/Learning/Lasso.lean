/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.ProximalGradient
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Soft thresholding and the lasso

The **soft-thresholding** operator with threshold `t ≥ 0` is
`S_t(y) = sign(y) max(|y| - t, 0)`.

* `Lasso.soft_prox`: the optimality inequality `t |S_t y| + (y - S_t y)(z - S_t y) ≤ t |z|`
  for every `z`; that is, `y - S_t y ∈ t ∂|·|(S_t y)`.
* `Lasso.soft_isMin`: `S_t y` is the unique minimizer of `½ (z - y)² + t |z|`, with quadratic
  growth `½ (z - S_t y)²`.
* `Lasso.soft_eq_zero_iff`: `S_t y = 0` iff `|y| ≤ t`; this is the source of sparsity.
* `Lasso.soft_firmly`, `Lasso.soft_lipschitz`: soft thresholding is firmly nonexpansive.
* `Lasso.lasso_isMin`: for an orthonormal design the lasso
  `min ½ ‖v - y‖² + t ‖v‖₁` is solved coordinatewise by `S_t`, and the support of the solution
  is `{i : |yᵢ| > t}` (`Lasso.support_lasso`).
* `Lasso.isProx_soft`: on `ℝⁿ`, coordinatewise soft thresholding with threshold `λ / L` is the
  proximal map of `λ ‖·‖₁` in the sense of `ProximalGradient.IsProx`. Hence the proximal
  gradient method with this map (ISTA) enjoys the `O(1/T)` rate of
  `ProximalGradient.sub_le`.

## References

* R. Tibshirani, *Regression shrinkage and selection via the lasso*, J. R. Stat. Soc. B 58
  (1996), 267–288.
* D. L. Donoho, I. M. Johnstone, *Ideal spatial adaptation by wavelet shrinkage*, Biometrika 81
  (1994), 425–455.
* I. Daubechies, M. Defrise, C. De Mol, *An iterative thresholding algorithm for linear inverse
  problems with a sparsity constraint*, Comm. Pure Appl. Math. 57 (2004), 1413–1457.
-/

open Finset

namespace Lasso

/-- Soft thresholding at level `t`. -/
noncomputable def soft (t y : ℝ) : ℝ := if t < y then y - t else if y < -t then y + t else 0

theorem soft_of_gt {t y : ℝ} (h : t < y) : soft t y = y - t := by simp [soft, h]

theorem soft_of_lt {t y : ℝ} (ht : 0 ≤ t) (h : y < -t) : soft t y = y + t := by
  have : ¬ t < y := by linarith
  simp [soft, this, h]

theorem soft_of_abs_le {t y : ℝ} (h : |y| ≤ t) : soft t y = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have : ¬ t < y := by linarith
  have : ¬ y < -t := by linarith
  simp [soft, *]

/-- **The prox optimality inequality**: `y - S_t y` is a subgradient of `t |·|` at `S_t y`. -/
theorem soft_prox {t : ℝ} (ht : 0 ≤ t) (y z : ℝ) :
    t * |soft t y| + (y - soft t y) * (z - soft t y) ≤ t * |z| := by
  rcases lt_or_ge t y with h | h
  · rw [soft_of_gt h, abs_of_pos (by linarith)]
    nlinarith [le_abs_self z]
  rcases lt_or_ge y (-t) with h' | h'
  · rw [soft_of_lt ht h', abs_of_neg (by linarith)]
    nlinarith [neg_abs_le z]
  · rw [soft_of_abs_le (abs_le.2 ⟨h', h⟩), abs_zero, mul_zero, zero_add, sub_zero, sub_zero]
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]; nlinarith
    · rw [abs_of_nonpos hz]; nlinarith

/-- **Soft thresholding minimizes `½ (z - y)² + t |z|`**, with quadratic growth. -/
theorem soft_isMin {t : ℝ} (ht : 0 ≤ t) (y z : ℝ) :
    (soft t y - y) ^ 2 / 2 + t * |soft t y| + (z - soft t y) ^ 2 / 2 ≤
      (z - y) ^ 2 / 2 + t * |z| := by
  have := soft_prox ht y z
  nlinarith

theorem soft_unique {t : ℝ} (ht : 0 ≤ t) {y z : ℝ}
    (hz : (z - y) ^ 2 / 2 + t * |z| ≤ (soft t y - y) ^ 2 / 2 + t * |soft t y|) :
    z = soft t y := by
  have := soft_isMin ht y z
  have : (z - soft t y) ^ 2 = 0 := by nlinarith [sq_nonneg (z - soft t y)]
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- **Sparsity**: soft thresholding kills exactly the inputs of size at most `t`. -/
theorem soft_eq_zero_iff {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : soft t y = 0 ↔ |y| ≤ t := by
  refine ⟨fun h => ?_, soft_of_abs_le⟩
  by_contra hy
  rcases lt_abs.1 (not_le.1 hy) with h' | h'
  · rw [soft_of_gt h'] at h; linarith
  · rw [soft_of_lt ht (by linarith)] at h; linarith

theorem soft_neg (t y : ℝ) (ht : 0 ≤ t) : soft t (-y) = -soft t y := by
  rcases lt_or_ge t y with h | h
  · rw [soft_of_gt h, soft_of_lt ht (by linarith)]; ring
  rcases lt_or_ge y (-t) with h' | h'
  · rw [soft_of_lt ht h', soft_of_gt (by linarith)]; ring
  · rw [soft_of_abs_le (abs_le.2 ⟨h', h⟩), soft_of_abs_le (by rw [abs_neg]; exact abs_le.2 ⟨h', h⟩),
      neg_zero]

/-- **Firm nonexpansiveness**: `(S y - S y')² ≤ (y - y')(S y - S y')`. -/
theorem soft_firmly {t : ℝ} (ht : 0 ≤ t) (y y' : ℝ) :
    (soft t y - soft t y') ^ 2 ≤ (y - y') * (soft t y - soft t y') := by
  have h1 := soft_prox ht y (soft t y')
  have h2 := soft_prox ht y' (soft t y)
  nlinarith

/-- Soft thresholding is `1`-Lipschitz. -/
theorem soft_lipschitz {t : ℝ} (ht : 0 ≤ t) (y y' : ℝ) :
    |soft t y - soft t y'| ≤ |y - y'| := by
  have h := soft_firmly ht y y'
  set a := soft t y - soft t y'
  set b := y - y'
  have h2 : |a| * |a| ≤ |b| * |a| := by
    rw [abs_mul_abs_self, ← abs_mul]
    nlinarith [le_abs_self (b * a)]
  rcases (abs_nonneg a).eq_or_lt with h0 | h0
  · rw [← h0]; exact abs_nonneg _
  · exact le_of_mul_le_mul_right h2 h0

section Vector

variable {ι : Type*} [Fintype ι]

/-- The lasso objective with an orthonormal design. -/
noncomputable def obj (t : ℝ) (y v : ι → ℝ) : ℝ := ∑ i, ((v i - y i) ^ 2 / 2 + t * |v i|)

/-- **The orthonormal lasso is solved by coordinatewise soft thresholding.** -/
theorem lasso_isMin {t : ℝ} (ht : 0 ≤ t) (y v : ι → ℝ) :
    obj t y (fun i => soft t (y i)) + ∑ i, (v i - soft t (y i)) ^ 2 / 2 ≤ obj t y v := by
  rw [obj, obj, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by have := soft_isMin ht (y i) (v i); linarith

omit [Fintype ι] in
/-- The support of the lasso solution is `{i : |yᵢ| > t}`. -/
theorem support_lasso {t : ℝ} (ht : 0 ≤ t) (y : ι → ℝ) (i : ι) :
    soft t (y i) ≠ 0 ↔ t < |y i| := by
  rw [Ne, soft_eq_zero_iff ht, not_le]

end Vector

section Prox

variable {n : ℕ}

/-- Coordinatewise soft thresholding on `ℝⁿ`. -/
noncomputable def softVec (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => soft t (y i)

/-- **Soft thresholding is the proximal map of the `ℓ₁` norm**: coordinatewise thresholding at
`λ / L` satisfies the prox optimality condition for `λ ‖·‖₁` with parameter `L`. -/
theorem isProx_soft {lam L : ℝ} (hlam : 0 ≤ lam) (hL : 0 < L) :
    ProximalGradient.IsProx (fun z : EuclideanSpace ℝ (Fin n) => lam * ∑ i, |z i|) Set.univ L
      (softVec (lam / L)) := by
  intro y
  refine ⟨Set.mem_univ _, fun z _ => ?_⟩
  have ht : 0 ≤ lam / L := div_nonneg hlam hL.le
  have key : ∀ i, lam * |soft (lam / L) (y i)| +
      L * ((y i - soft (lam / L) (y i)) * (z i - soft (lam / L) (y i))) ≤ lam * |z i| := by
    intro i
    have hc : L * (lam / L) = lam := mul_div_cancel₀ _ hL.ne'
    have e1 : lam * |soft (lam / L) (y i)| = L * (lam / L * |soft (lam / L) (y i)|) := by
      rw [← mul_assoc, hc]
    have e2 : lam * |z i| = L * (lam / L * |z i|) := by rw [← mul_assoc, hc]
    rw [e1, e2, ← mul_add]
    exact mul_le_mul_of_nonneg_left (soft_prox ht _ _) hL.le
  simp only [softVec, PiLp.inner_apply, PiLp.sub_apply, PiLp.toLp_apply, RCLike.inner_apply,
    conj_trivial]
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [mul_comm (z.ofLp i - _)]; exact key i

end Prox

end Lasso
