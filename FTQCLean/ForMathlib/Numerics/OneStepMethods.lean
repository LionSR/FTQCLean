/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Convergence of one-step methods for ODEs

A one-step method with step `h > 0` computes `u_{n+1} = u_n + h Φ_n(u_n)` in a normed group
`E`.  Euler's method is `Φ_n = f(t_n, ·)`; Runge–Kutta methods have other increment functions.
Let `y_n` be the exact solution at the grid points.  Two properties combine:

* **stability**: `Φ_n` is `L`-Lipschitz;
* **consistency**: the local truncation error `‖y_{n+1} - y_n - h Φ_n(y_n)‖` is at most `τ`.

Together they give **convergence** (`error_le`):

`‖y_n - u_n‖ ≤ (1 + hL)^n ‖y_0 - u_0‖ + τ ((1 + hL)^n - 1)/(hL)`

and hence (`error_le_exp`), with `T = n h`,

`‖y_n - u_n‖ ≤ e^{LT} ‖y_0 - u_0‖ + (τ / (hL)) (e^{LT} - 1)`.

For a method of order `p` (`τ ≤ C h^{p+1}`) the global error is `O(h^p)` (`error_le_order`).
Euler's method has `p = 1`.

The engine is the **discrete Grönwall inequality** (`gronwall`): if
`a_{n+1} ≤ (1 + δ) a_n + β` then `a_n ≤ (1+δ)^n a_0 + β ∑_{k<n} (1+δ)^k`.
-/

open Finset Real

namespace OneStepMethods

/-- **Discrete Grönwall inequality.** -/
theorem gronwall {a : ℕ → ℝ} {δ β : ℝ} (hδ : 0 ≤ δ) (h : ∀ n, a (n + 1) ≤ (1 + δ) * a n + β)
    (n : ℕ) : a n ≤ (1 + δ) ^ n * a 0 + β * ∑ k ∈ range n, (1 + δ) ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ 1 + δ := by linarith
    calc a (n + 1) ≤ (1 + δ) * a n + β := h n
      _ ≤ (1 + δ) * ((1 + δ) ^ n * a 0 + β * ∑ k ∈ range n, (1 + δ) ^ k) + β := by
          gcongr
      _ = (1 + δ) ^ (n + 1) * a 0 + β * ∑ k ∈ range (n + 1), (1 + δ) ^ k := by
          rw [sum_range_succ', pow_zero, pow_succ]
          simp only [pow_succ, ← sum_mul]
          ring

/-- Closed form of the geometric sum for `δ > 0`. -/
theorem geom_sum_eq' {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∑ k ∈ range n, (1 + δ) ^ k = ((1 + δ) ^ n - 1) / δ := by
  rw [geom_sum_eq (by linarith : (1 + δ) ≠ 1)]
  congr 1
  ring

/-- `(1 + δ)^n ≤ e^{nδ}`. -/
theorem one_add_pow_le_exp {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) : (1 + δ) ^ n ≤ exp (n * δ) := by
  rw [show exp (n * δ) = exp δ ^ n by rw [← exp_natCast_mul]]
  have h1 : 1 + δ ≤ exp δ := by linarith [add_one_le_exp δ]
  exact pow_le_pow_left₀ (by linarith) h1 n

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The one-step method `u_{n+1} = u_n + h Φ_n(u_n)`. -/
def method (h : ℝ) (Φ : ℕ → E → E) (u₀ : E) : ℕ → E
  | 0 => u₀
  | n + 1 => method h Φ u₀ n + h • Φ n (method h Φ u₀ n)

/-- **Convergence of one-step methods.**  Stability (`Φ_n` is `L`-Lipschitz) plus consistency
(local truncation error `≤ τ`) bound the global error. -/
theorem error_le {h L τ : ℝ} (hh : 0 < h) (hL : 0 < L) {Φ : ℕ → E → E}
    (hlip : ∀ n x y, ‖Φ n x - Φ n y‖ ≤ L * ‖x - y‖) (y : ℕ → E)
    (hcons : ∀ n, ‖y (n + 1) - y n - h • Φ n (y n)‖ ≤ τ) (u₀ : E) (n : ℕ) :
    ‖y n - method h Φ u₀ n‖ ≤
      (1 + h * L) ^ n * ‖y 0 - u₀‖ + τ * (((1 + h * L) ^ n - 1) / (h * L)) := by
  have hδ : 0 < h * L := mul_pos hh hL
  have step : ∀ m, ‖y (m + 1) - method h Φ u₀ (m + 1)‖ ≤
      (1 + h * L) * ‖y m - method h Φ u₀ m‖ + τ := by
    intro m
    set u := method h Φ u₀ m
    have hsplit : y (m + 1) - method h Φ u₀ (m + 1) =
        (y (m + 1) - y m - h • Φ m (y m)) + ((y m - u) + h • (Φ m (y m) - Φ m u)) := by
      simp only [method, u, smul_sub]
      abel
    rw [hsplit]
    calc ‖(y (m + 1) - y m - h • Φ m (y m)) + ((y m - u) + h • (Φ m (y m) - Φ m u))‖
        ≤ τ + (‖y m - u‖ + h * (L * ‖y m - u‖)) := by
          refine (norm_add_le _ _).trans (add_le_add (hcons m) ?_)
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_smul, Real.norm_of_nonneg hh.le]
          exact mul_le_mul_of_nonneg_left (hlip m _ _) hh.le
      _ = (1 + h * L) * ‖y m - u‖ + τ := by ring
  have := gronwall (a := fun m => ‖y m - method h Φ u₀ m‖) hδ.le step n
  rw [geom_sum_eq' hδ] at this
  simpa [method] using this

/-- **Exponential form.**  With `T = n h`,
`‖y_n - u_n‖ ≤ e^{LT} ‖y_0 - u_0‖ + (τ/(hL)) (e^{LT} - 1)`. -/
theorem error_le_exp {h L τ : ℝ} (hh : 0 < h) (hL : 0 < L) (hτ : 0 ≤ τ) {Φ : ℕ → E → E}
    (hlip : ∀ n x y, ‖Φ n x - Φ n y‖ ≤ L * ‖x - y‖) (y : ℕ → E)
    (hcons : ∀ n, ‖y (n + 1) - y n - h • Φ n (y n)‖ ≤ τ) (u₀ : E) (n : ℕ) :
    ‖y n - method h Φ u₀ n‖ ≤
      exp (L * (n * h)) * ‖y 0 - u₀‖ + τ / (h * L) * (exp (L * (n * h)) - 1) := by
  have hδ : 0 < h * L := mul_pos hh hL
  have hE := one_add_pow_le_exp hδ.le n
  rw [show (n : ℝ) * (h * L) = L * (n * h) by ring] at hE
  refine (error_le hh hL hlip y hcons u₀ n).trans ?_
  have h1 : (1 + h * L) ^ n * ‖y 0 - u₀‖ ≤ exp (L * (n * h)) * ‖y 0 - u₀‖ :=
    mul_le_mul_of_nonneg_right hE (norm_nonneg _)
  have h2 : τ * (((1 + h * L) ^ n - 1) / (h * L)) ≤ τ / (h * L) * (exp (L * (n * h)) - 1) := by
    rw [mul_div_assoc', div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hδ.le
    exact mul_le_mul_of_nonneg_left (by linarith) hτ
  linarith

/-- **Order of convergence.**  If the local truncation error is at most `C h^{p+1}`, the global
error up to time `T = n h` with exact initial data is at most `(C/L) (e^{LT} - 1) h^p`. -/
theorem error_le_order {h L C : ℝ} {p : ℕ} (hh : 0 < h) (hL : 0 < L) (hC : 0 ≤ C)
    {Φ : ℕ → E → E} (hlip : ∀ n x y, ‖Φ n x - Φ n y‖ ≤ L * ‖x - y‖) (y : ℕ → E)
    (hcons : ∀ n, ‖y (n + 1) - y n - h • Φ n (y n)‖ ≤ C * h ^ (p + 1)) (n : ℕ) :
    ‖y n - method h Φ (y 0) n‖ ≤ C / L * (exp (L * (n * h)) - 1) * h ^ p := by
  have := error_le_exp hh hL (by positivity) hlip y hcons (y 0) n
  rw [sub_self, norm_zero, mul_zero, zero_add] at this
  refine this.trans (le_of_eq ?_)
  field_simp
  ring

/-- **Euler's method** `u_{n+1} = u_n + h f(t_n, u_n)` is the one-step method with `Φ_n = f_n`;
for a solution with `‖y_{n+1} - y_n - h f_n(y_n)‖ ≤ M h²/2` it converges with order one. -/
theorem euler_error_le {h L M : ℝ} (hh : 0 < h) (hL : 0 < L) (hM : 0 ≤ M) {f : ℕ → E → E}
    (hlip : ∀ n x y, ‖f n x - f n y‖ ≤ L * ‖x - y‖) (y : ℕ → E)
    (hcons : ∀ n, ‖y (n + 1) - y n - h • f n (y n)‖ ≤ M / 2 * h ^ 2) (n : ℕ) :
    ‖y n - method h f (y 0) n‖ ≤ M / 2 / L * (exp (L * (n * h)) - 1) * h :=
  by simpa using error_le_order (p := 1) hh hL (by positivity) hlip y hcons n

end OneStepMethods
