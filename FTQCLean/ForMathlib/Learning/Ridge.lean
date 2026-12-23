/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Ridge regression

For a design `X` with `n` observations and `p` features, responses `y`, and penalty `λ > 0`,
**ridge regression** minimizes `J_λ(v) = ‖X v - y‖² + λ ‖v‖²`.

* `Ridge.exists_normalEq`: the ridge normal equations `Xᵀ (X w - y) + λ w = 0` have a solution
  (the operator `XᵀX + λ I` is injective, hence invertible).
* `Ridge.J_eq` (completing the square): if `w` solves them, then
  `J_λ(v) = J_λ(w) + ‖X (v - w)‖² + λ ‖v - w‖²`. Hence `w` is the unique minimizer
  (`Ridge.isMin`, `Ridge.eq_of_isMin`).
* `Ridge.shrink`: `λ ‖w‖² ≤ ‖y‖²`, so the ridge solution tends to `0` as `λ → ∞`.
* `Ridge.norm_anti`, `Ridge.resid_mono` (the regularization path): as `λ` grows, `‖w_λ‖`
  decreases and the residual `‖X w_λ - y‖` increases.

## References

* A. E. Hoerl, R. W. Kennard, *Ridge regression: biased estimation for nonorthogonal problems*,
  Technometrics 12 (1970), 55–67.
* A. N. Tikhonov, *On the stability of inverse problems*, Dokl. Akad. Nauk SSSR 39 (1943).
-/

open Finset

namespace Ridge

variable {n p : ℕ}

/-- The fitted values `X v`. -/
def fit (X : Fin n → Fin p → ℝ) (v : Fin p → ℝ) (i : Fin n) : ℝ := ∑ l, X i l * v l

/-- The ridge objective `‖X v - y‖² + λ ‖v‖²`. -/
def J (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (lam : ℝ) (v : Fin p → ℝ) : ℝ :=
  ∑ i, (fit X v i - y i) ^ 2 + lam * ∑ l, v l ^ 2

/-- The ridge normal equations `Xᵀ (X w - y) + λ w = 0`. -/
def NormalEq (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (lam : ℝ) (w : Fin p → ℝ) : Prop :=
  ∀ k, ∑ i, (fit X w i - y i) * X i k + lam * w k = 0

theorem fit_sub (X : Fin n → Fin p → ℝ) (v w : Fin p → ℝ) (i : Fin n) :
    fit X v i = fit X w i + fit X (v - w) i := by
  simp only [fit, Pi.sub_apply, mul_sub, sum_sub_distrib]
  ring

/-- `⟨r, X d⟩ = ⟨Xᵀ r, d⟩`. -/
theorem sum_mul_fit (X : Fin n → Fin p → ℝ) (r : Fin n → ℝ) (d : Fin p → ℝ) :
    ∑ i, r i * fit X d i = ∑ l, d l * ∑ i, r i * X i l := by
  simp only [fit, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring

/-- **Completing the square.** -/
theorem J_eq {X : Fin n → Fin p → ℝ} {y : Fin n → ℝ} {lam : ℝ} {w : Fin p → ℝ}
    (hw : NormalEq X y lam w) (v : Fin p → ℝ) :
    J X y lam v = J X y lam w + ∑ i, fit X (v - w) i ^ 2 + lam * ∑ l, (v l - w l) ^ 2 := by
  have hcross : ∑ i, (fit X w i - y i) * fit X (v - w) i + lam * ∑ l, w l * (v l - w l) = 0 := by
    rw [sum_mul_fit, mul_sum, ← sum_add_distrib]
    refine sum_eq_zero fun l _ => ?_
    simp only [Pi.sub_apply]
    have := hw l
    linear_combination (v l - w l) * this
  have h1 : ∀ i, (fit X v i - y i) ^ 2 = (fit X w i - y i) ^ 2 + fit X (v - w) i ^ 2 +
      2 * ((fit X w i - y i) * fit X (v - w) i) := fun i => by rw [fit_sub X v w i]; ring
  have h2 : ∀ l, v l ^ 2 = w l ^ 2 + (v l - w l) ^ 2 + 2 * (w l * (v l - w l)) := fun l => by
    ring
  simp only [J, h1, h2, sum_add_distrib, ← mul_sum]
  linear_combination 2 * hcross

/-- The ridge solution minimizes the objective. -/
theorem isMin {X : Fin n → Fin p → ℝ} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {w : Fin p → ℝ} (hw : NormalEq X y lam w) (v : Fin p → ℝ) :
    J X y lam w ≤ J X y lam v := by
  rw [J_eq hw v]
  have := sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (fit X (v - w) i)
  have := mul_nonneg hlam (sum_nonneg fun l (_ : l ∈ univ) => sq_nonneg (v l - w l))
  linarith

/-- **Uniqueness**: for `λ > 0`, any minimizer equals the ridge solution. -/
theorem eq_of_isMin {X : Fin n → Fin p → ℝ} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {w : Fin p → ℝ} (hw : NormalEq X y lam w) {v : Fin p → ℝ}
    (hv : J X y lam v ≤ J X y lam w) : v = w := by
  rw [J_eq hw v] at hv
  have h1 := sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (fit X (v - w) i)
  have h2 : ∑ l, (v l - w l) ^ 2 = 0 := by
    have := sum_nonneg fun l (_ : l ∈ univ) => sq_nonneg (v l - w l)
    nlinarith
  funext l
  have := (sum_eq_zero_iff_of_nonneg fun l (_ : l ∈ univ) => sq_nonneg (v l - w l)).1 h2 l
    (mem_univ _)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- The operator `XᵀX + λ I`. -/
def op (X : Fin n → Fin p → ℝ) (lam : ℝ) : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) where
  toFun v k := ∑ i, fit X v i * X i k + lam * v k
  map_add' v w := by
    funext k
    simp only [fit, Pi.add_apply, mul_add, sum_add_distrib, add_mul]
    ring
  map_smul' c v := by
    funext k
    simp only [fit, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, sum_mul, mul_add, mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
    · ring

theorem op_injective (X : Fin n → Fin p → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Function.Injective (op X lam) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have hk : ∀ k, ∑ i, fit X v i * X i k + lam * v k = 0 := fun k => congrFun hv k
  have hq : ∑ i, fit X v i ^ 2 + lam * ∑ l, v l ^ 2 = 0 := by
    have := sum_mul_fit X (fit X v) v
    have hz : ∑ l, v l * (∑ i, fit X v i * X i l + lam * v l) = 0 :=
      sum_eq_zero fun l _ => by rw [hk l, mul_zero]
    simp only [mul_add, sum_add_distrib, ← this] at hz
    rw [mul_sum]
    convert hz using 2
    · exact sum_congr rfl fun i _ => by ring
    · exact sum_congr rfl fun l _ => by ring
  have h1 := sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (fit X v i)
  have h2 : ∑ l, v l ^ 2 = 0 := by
    have := sum_nonneg fun l (_ : l ∈ univ) => sq_nonneg (v l)
    nlinarith
  funext l
  exact pow_eq_zero_iff two_ne_zero |>.1
    ((sum_eq_zero_iff_of_nonneg fun l (_ : l ∈ univ) => sq_nonneg (v l)).1 h2 l (mem_univ _))

/-- **Existence**: for `λ > 0` the ridge normal equations have a solution. -/
theorem exists_normalEq (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ w, NormalEq X y lam w := by
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 (op_injective X hlam)
    fun k => ∑ i, y i * X i k
  refine ⟨w, fun k => ?_⟩
  have := congrFun hw k
  simp only [op, LinearMap.coe_mk, AddHom.coe_mk] at this
  simp only [sub_mul, sum_sub_distrib]
  linarith

/-- **Shrinkage**: `‖X w - y‖² + λ ‖w‖² ≤ ‖y‖²`; in particular `λ ‖w‖² ≤ ‖y‖²`. -/
theorem shrink {X : Fin n → Fin p → ℝ} {y : Fin n → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {w : Fin p → ℝ} (hw : NormalEq X y lam w) : lam * ∑ l, w l ^ 2 ≤ ∑ i, y i ^ 2 := by
  have h := isMin hlam hw 0
  have h0 : J X y lam 0 = ∑ i, y i ^ 2 := by simp [J, fit]
  rw [h0, J] at h
  have := sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (fit X w i - y i)
  linarith

/-- **The regularization path, norm**: a larger penalty gives a smaller solution. -/
theorem norm_anti {X : Fin n → Fin p → ℝ} {y : Fin n → ℝ} {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁)
    (h12 : lam₁ < lam₂) {w₁ w₂ : Fin p → ℝ} (hw₁ : NormalEq X y lam₁ w₁)
    (hw₂ : NormalEq X y lam₂ w₂) : ∑ l, w₂ l ^ 2 ≤ ∑ l, w₁ l ^ 2 := by
  have a := isMin h₁ hw₁ w₂
  have b := isMin (h₁.trans h12.le) hw₂ w₁
  simp only [J] at a b
  nlinarith

/-- **The regularization path, fit**: a larger penalty gives a larger residual. -/
theorem resid_mono {X : Fin n → Fin p → ℝ} {y : Fin n → ℝ} {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁)
    (h12 : lam₁ < lam₂) {w₁ w₂ : Fin p → ℝ} (hw₁ : NormalEq X y lam₁ w₁)
    (hw₂ : NormalEq X y lam₂ w₂) :
    ∑ i, (fit X w₁ i - y i) ^ 2 ≤ ∑ i, (fit X w₂ i - y i) ^ 2 := by
  have a := isMin h₁ hw₁ w₂
  have hn := norm_anti h₁ h12 hw₁ hw₂
  simp only [J] at a
  nlinarith

end Ridge
