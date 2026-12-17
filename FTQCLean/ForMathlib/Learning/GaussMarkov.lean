/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Gauss–Markov theorem

Linear model `y = X β + ε` with `n` observations and `p` parameters, and homoscedastic
uncorrelated noise: `E εᵢ = 0`, `E εᵢ εⱼ = σ² δᵢⱼ` (the noise has a finitely supported law `μ`
on a sample space `Ω`). A *linear estimator* of `⟨c, β⟩` is `⟨a, y⟩`.

* `GaussMarkov.mean_est`, `GaussMarkov.unbiased_iff`: `⟨a, y⟩` is unbiased for every `β` iff
  `Xᵀ a = c`.
* `GaussMarkov.var_est`: its variance is `σ² ‖a‖²`.
* `GaussMarkov.norm_sq_le` / `GaussMarkov.gauss_markov`: the ordinary-least-squares weights
  `a* = X w`, with `w` solving the normal equations `XᵀX w = c`, have minimal norm among all
  `a` with `Xᵀ a = c`; so **OLS is the best linear unbiased estimator (BLUE)**:
  `Var(OLS) ≤ Var(⟨a, y⟩)` for every linear unbiased estimator.

**Proof.** `a - a*` is orthogonal to the columns of `X` while `a*` lies in their span, so
`‖a‖² = ‖a*‖² + ‖a - a*‖²` (Pythagoras).

## References

* C. F. Gauss, *Theoria combinationis observationum erroribus minimis obnoxiae* (1823).
* A. A. Markov, *Wahrscheinlichkeitsrechnung* (1912).
-/

open Finset

namespace GaussMarkov

variable {n p : ℕ}

/-- The weights `Xᵀ a`. -/
def tmul (X : Fin n → Fin p → ℝ) (a : Fin n → ℝ) (k : Fin p) : ℝ := ∑ i, a i * X i k

/-- The OLS weights `a* = X w`. -/
def ols (X : Fin n → Fin p → ℝ) (w : Fin p → ℝ) (i : Fin n) : ℝ := ∑ l, X i l * w l

/-- The normal equations `XᵀX w = c`. -/
def NormalEq (X : Fin n → Fin p → ℝ) (w c : Fin p → ℝ) : Prop := ∀ k, tmul X (ols X w) k = c k

/-- **Minimum norm**: OLS weights have the least norm among all `a` with `Xᵀ a = c`. -/
theorem norm_sq_eq (X : Fin n → Fin p → ℝ) {w c : Fin p → ℝ} (hw : NormalEq X w c)
    {a : Fin n → ℝ} (ha : ∀ k, tmul X a k = c k) :
    ∑ i, a i ^ 2 = ∑ i, ols X w i ^ 2 + ∑ i, (a i - ols X w i) ^ 2 := by
  have horth : ∑ i, ols X w i * (a i - ols X w i) = 0 := by
    have h0 : ∀ l, ∑ i, (a i - ols X w i) * X i l = 0 := fun l => by
      have := (ha l).trans (hw l).symm
      simp only [tmul] at this
      simp only [sub_mul, sum_sub_distrib, this, sub_self]
    calc ∑ i, ols X w i * (a i - ols X w i)
        = ∑ l, w l * ∑ i, (a i - ols X w i) * X i l := by
          simp only [ols, sum_mul, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
      _ = 0 := by simp [h0]
  have : ∀ i, a i ^ 2 = ols X w i ^ 2 + (a i - ols X w i) ^ 2 +
      2 * (ols X w i * (a i - ols X w i)) := fun i => by ring
  simp only [this, sum_add_distrib, ← mul_sum, horth, mul_zero, add_zero]

theorem norm_sq_le (X : Fin n → Fin p → ℝ) {w c : Fin p → ℝ} (hw : NormalEq X w c)
    {a : Fin n → ℝ} (ha : ∀ k, tmul X a k = c k) : ∑ i, ols X w i ^ 2 ≤ ∑ i, a i ^ 2 := by
  rw [norm_sq_eq X hw ha]
  linarith [sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (a i - ols X w i)]

variable {Ω : Type*} [Fintype Ω]

/-- The noise law: `E εᵢ = 0`, `E εᵢ εⱼ = σ² δᵢⱼ`. -/
structure Noise (μ : Ω → ℝ) (ε : Ω → Fin n → ℝ) (σ : ℝ) : Prop where
  total : ∑ ω, μ ω = 1
  mean : ∀ i, ∑ ω, μ ω * ε ω i = 0
  cov : ∀ i j, ∑ ω, μ ω * (ε ω i * ε ω j) = if i = j then σ ^ 2 else 0

/-- The observations `y = X β + ε`. -/
def obs (X : Fin n → Fin p → ℝ) (β : Fin p → ℝ) (ε : Ω → Fin n → ℝ) (ω : Ω) (i : Fin n) : ℝ :=
  ∑ k, X i k * β k + ε ω i

/-- The linear estimator `⟨a, y⟩`. -/
def est (a : Fin n → ℝ) (y : Fin n → ℝ) : ℝ := ∑ i, a i * y i

omit [Fintype Ω] in
theorem est_obs (X : Fin n → Fin p → ℝ) (β : Fin p → ℝ) (ε : Ω → Fin n → ℝ) (a : Fin n → ℝ)
    (ω : Ω) : est a (obs X β ε ω) = ∑ k, tmul X a k * β k + ∑ i, a i * ε ω i := by
  simp only [est, obs, mul_add, sum_add_distrib, add_left_inj]
  simp only [tmul, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

/-- The mean of a linear estimator is `⟨Xᵀ a, β⟩`. -/
theorem mean_est {μ : Ω → ℝ} {ε : Ω → Fin n → ℝ} {σ : ℝ} (hN : Noise μ ε σ)
    (X : Fin n → Fin p → ℝ) (β : Fin p → ℝ) (a : Fin n → ℝ) :
    ∑ ω, μ ω * est a (obs X β ε ω) = ∑ k, tmul X a k * β k := by
  have h2 : ∑ ω, μ ω * ∑ i, a i * ε ω i = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    have : ∑ ω, μ ω * (a i * ε ω i) = a i * ∑ ω, μ ω * ε ω i := by
      rw [mul_sum]
      exact sum_congr rfl fun ω _ => by ring
    rw [this, hN.mean, mul_zero]
  calc ∑ ω, μ ω * est a (obs X β ε ω)
      = ∑ ω, (μ ω * ∑ k, tmul X a k * β k + μ ω * ∑ i, a i * ε ω i) :=
        sum_congr rfl fun ω _ => by rw [est_obs, mul_add]
    _ = (∑ ω, μ ω) * (∑ k, tmul X a k * β k) + ∑ ω, μ ω * ∑ i, a i * ε ω i := by
        rw [sum_add_distrib, sum_mul]
    _ = ∑ k, tmul X a k * β k := by rw [hN.total, h2]; ring

/-- **Unbiasedness** for every `β` is the constraint `Xᵀ a = c`. -/
theorem unbiased_iff {μ : Ω → ℝ} {ε : Ω → Fin n → ℝ} {σ : ℝ} (hN : Noise μ ε σ)
    (X : Fin n → Fin p → ℝ) (a : Fin n → ℝ) (c : Fin p → ℝ) :
    (∀ β, ∑ ω, μ ω * est a (obs X β ε ω) = ∑ k, c k * β k) ↔ ∀ k, tmul X a k = c k := by
  constructor
  · intro h k
    have := h fun l => if l = k then 1 else 0
    simpa [mean_est hN] using this
  · intro h β
    rw [mean_est hN]
    exact sum_congr rfl fun k _ => by rw [h k]

/-- **The variance** of a linear estimator is `σ² ‖a‖²`. -/
theorem var_est {μ : Ω → ℝ} {ε : Ω → Fin n → ℝ} {σ : ℝ} (hN : Noise μ ε σ)
    (X : Fin n → Fin p → ℝ) (β : Fin p → ℝ) (a : Fin n → ℝ) :
    ∑ ω, μ ω * (est a (obs X β ε ω) - ∑ k, tmul X a k * β k) ^ 2 = σ ^ 2 * ∑ i, a i ^ 2 := by
  have hdev : ∀ ω, est a (obs X β ε ω) - ∑ k, tmul X a k * β k = ∑ i, a i * ε ω i :=
    fun ω => by rw [est_obs]; ring
  calc ∑ ω, μ ω * (est a (obs X β ε ω) - ∑ k, tmul X a k * β k) ^ 2
      = ∑ ω, ∑ i, ∑ j, a i * a j * (μ ω * (ε ω i * ε ω j)) :=
        sum_congr rfl fun ω _ => by
          rw [hdev ω, sq, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, a i * a j * ∑ ω, μ ω * (ε ω i * ε ω j) := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm
    _ = ∑ i, a i * a i * σ ^ 2 := sum_congr rfl fun i _ => by
        simp only [hN.cov, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    _ = σ ^ 2 * ∑ i, a i ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring

/-- **The Gauss–Markov theorem**: OLS is the best linear unbiased estimator. -/
theorem gauss_markov {μ : Ω → ℝ} {ε : Ω → Fin n → ℝ} {σ : ℝ} (hN : Noise μ ε σ)
    (X : Fin n → Fin p → ℝ) {w c : Fin p → ℝ} (hw : NormalEq X w c) (β : Fin p → ℝ)
    {a : Fin n → ℝ}
    (ha : ∀ β, ∑ ω, μ ω * est a (obs X β ε ω) = ∑ k, c k * β k) :
    ∑ ω, μ ω * (est (ols X w) (obs X β ε ω) - ∑ k, c k * β k) ^ 2 ≤
      ∑ ω, μ ω * (est a (obs X β ε ω) - ∑ k, c k * β k) ^ 2 := by
  have ha' := (unbiased_iff hN X a c).1 ha
  have hc : ∀ k, tmul X a k * β k = c k * β k := fun k => by rw [ha' k]
  have hw' : ∀ k, tmul X (ols X w) k * β k = c k * β k := fun k => by rw [hw k]
  have e1 := var_est hN X β a
  have e2 := var_est hN X β (ols X w)
  simp only [hc] at e1
  simp only [hw'] at e2
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left (norm_sq_le X hw ha') (sq_nonneg σ)

end GaussMarkov
