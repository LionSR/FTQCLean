/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Numerics.FiniteDifferenceError
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Field.GeomSum

/-!
# Global error of the explicit Euler method

For the scalar initial value problem `y' = F(t, y)`, with `F` Lipschitz in `y` (constant `L`)
and solution `y` satisfying `|y''| ≤ M`, the explicit Euler method
`u_{n+1} = u_n + h F(t_n, u_n)`, `t_n = t₀ + n h`, started at `u₀ = y(t₀)`, satisfies
`|y(t_N) - u_N| ≤ (M h / (2 L)) (exp(L N h) - 1)`: the method is **convergent of order one**.

* `discrete_gronwall`: `a_{n+1} ≤ q a_n + b` gives `a_N ≤ q^N a_0 + b ∑_{k<N} q^k`;
* `geom_le`: `∑_{k<N} (1 + L h)^k ≤ (exp(L N h) - 1) / (L h)`;
* `local_error`: the local truncation error `|y(t + h) - y(t) - h F(t, y(t))| ≤ M h² / 2`
  (from `FiniteDifferenceError`);
* `error_step`: `|e_{n+1}| ≤ (1 + L h) |e_n| + M h² / 2`;
* `euler_global_error`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I*, §I.7
  (Springer, 1993).
-/

open Finset

namespace EulerMethod

/-- **The discrete Grönwall inequality**. -/
theorem discrete_gronwall {a : ℕ → ℝ} {q b : ℝ} (hq : 0 ≤ q) (h : ∀ n, a (n + 1) ≤ q * a n + b)
    (N : ℕ) : a N ≤ q ^ N * a 0 + b * ∑ k ∈ range N, q ^ k := by
  induction N with
  | zero => simp
  | succ N ih =>
    calc a (N + 1) ≤ q * a N + b := h N
      _ ≤ q * (q ^ N * a 0 + b * ∑ k ∈ range N, q ^ k) + b := by gcongr
      _ = q ^ (N + 1) * a 0 + b * ∑ k ∈ range (N + 1), q ^ k := by
          have : ∑ k ∈ range N, q ^ (k + 1) = q * ∑ k ∈ range N, q ^ k := by
            rw [mul_sum]; exact sum_congr rfl fun k _ => pow_succ' q k
          rw [sum_range_succ', this, pow_zero]
          ring

theorem geom_le {L h : ℝ} (hL : 0 < L) (hh : 0 < h) (N : ℕ) :
    ∑ k ∈ range N, (1 + L * h) ^ k ≤ (Real.exp (L * (N * h)) - 1) / (L * h) := by
  have hLh : 0 < L * h := mul_pos hL hh
  rw [geom_sum_eq (by linarith), le_div_iff₀ hLh]
  have : (1 + L * h - 1) = L * h := by ring
  rw [this, div_mul_cancel₀ _ hLh.ne']
  have h1 : 1 + L * h ≤ Real.exp (L * h) := by linarith [Real.add_one_le_exp (L * h)]
  have h2 : (1 + L * h) ^ N ≤ Real.exp (L * h) ^ N := pow_le_pow_left₀ (by linarith) h1 N
  rw [← Real.exp_natCast_mul] at h2
  have : (N : ℝ) * (L * h) = L * (N * h) := by ring
  rw [this] at h2
  linarith

variable {F : ℝ → ℝ → ℝ} {y y'' : ℝ → ℝ} {L M : ℝ}

/-- **The local truncation error of Euler's method**. -/
theorem local_error (hy : ∀ t, HasDerivAt y (F t (y t)) t)
    (hy' : ∀ t, HasDerivAt (fun s => F s (y s)) (y'' t) t) (hM : ∀ t, |y'' t| ≤ M) (t : ℝ)
    {h : ℝ} (hh : 0 < h) : |y (t + h) - y t - h * F t (y t)| ≤ M * h ^ 2 / 2 := by
  have := FiniteDifferenceError.forward_error (f := y) (f' := fun s => F s (y s)) hy hy' hM t hh
  have heq : y (t + h) - y t - h * F t (y t) = h * ((y (t + h) - y t) / h - F t (y t)) := by
    field_simp
  rw [heq, abs_mul, abs_of_pos hh]
  calc h * |(y (t + h) - y t) / h - F t (y t)| ≤ h * (M * h / 2) :=
        mul_le_mul_of_nonneg_left this hh.le
    _ = M * h ^ 2 / 2 := by ring

/-- The Euler iterates. -/
def euler (F : ℝ → ℝ → ℝ) (t₀ u₀ h : ℝ) : ℕ → ℝ
  | 0 => u₀
  | n + 1 => euler F t₀ u₀ h n + h * F (t₀ + n * h) (euler F t₀ u₀ h n)

/-- **One step of the error recursion**. -/
theorem error_step (hy : ∀ t, HasDerivAt y (F t (y t)) t)
    (hy' : ∀ t, HasDerivAt (fun s => F s (y s)) (y'' t) t) (hM : ∀ t, |y'' t| ≤ M)
    (hF : ∀ t u v, |F t u - F t v| ≤ L * |u - v|) (t₀ : ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    |y (t₀ + (n + 1 : ℕ) * h) - euler F t₀ (y t₀) h (n + 1)| ≤
      (1 + L * h) * |y (t₀ + n * h) - euler F t₀ (y t₀) h n| + M * h ^ 2 / 2 := by
  set t := t₀ + n * h
  set u := euler F t₀ (y t₀) h n
  have ht : t₀ + ((n + 1 : ℕ) : ℝ) * h = t + h := by push_cast; ring
  rw [ht, euler]
  have hloc := local_error hy hy' hM t hh
  have hlip := hF t (y t) u
  have : y (t + h) - (u + h * F t u) =
      (y (t + h) - y t - h * F t (y t)) + ((y t - u) + h * (F t (y t) - F t u)) := by ring
  rw [this]
  calc |(y (t + h) - y t - h * F t (y t)) + ((y t - u) + h * (F t (y t) - F t u))|
      ≤ |y (t + h) - y t - h * F t (y t)| + (|y t - u| + |h * (F t (y t) - F t u)|) :=
        (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ M * h ^ 2 / 2 + (|y t - u| + h * (L * |y t - u|)) := by
        rw [abs_mul, abs_of_pos hh]
        gcongr
    _ = (1 + L * h) * |y t - u| + M * h ^ 2 / 2 := by ring

/-- **Euler's method converges with order one**. -/
theorem euler_global_error (hy : ∀ t, HasDerivAt y (F t (y t)) t)
    (hy' : ∀ t, HasDerivAt (fun s => F s (y s)) (y'' t) t) (hM : ∀ t, |y'' t| ≤ M)
    (hF : ∀ t u v, |F t u - F t v| ≤ L * |u - v|) (hL : 0 < L) (t₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (N : ℕ) :
    |y (t₀ + N * h) - euler F t₀ (y t₀) h N| ≤
      M * h / (2 * L) * (Real.exp (L * (N * h)) - 1) := by
  set a : ℕ → ℝ := fun n => |y (t₀ + n * h) - euler F t₀ (y t₀) h n|
  have hq : 0 ≤ 1 + L * h := by nlinarith
  have hG := discrete_gronwall (a := a) hq (fun n => by
    have := error_step hy hy' hM hF t₀ hh n
    simpa [a] using this) N
  have ha0 : a 0 = 0 := by simp [a, euler]
  rw [ha0, mul_zero, zero_add] at hG
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hgeom := geom_le hL hh N
  calc a N ≤ M * h ^ 2 / 2 * ∑ k ∈ range N, (1 + L * h) ^ k := hG
    _ ≤ M * h ^ 2 / 2 * ((Real.exp (L * (N * h)) - 1) / (L * h)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = M * h / (2 * L) * (Real.exp (L * (N * h)) - 1) := by
        field_simp

end EulerMethod
