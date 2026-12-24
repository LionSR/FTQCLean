/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Stability implies convergence (the easy half of Lax–Richtmyer)

A one-step linear scheme `u_{n+1} = S u_n` is applied to a problem whose exact solution satisfies
`v_{n+1} = S v_n + τ_n`, with `τ_n` the *local truncation errors*. The global error
`e_n = v_n - u_n` then obeys `e_{n+1} = S e_n + τ_n`.

* `duhamel`: the **discrete Duhamel formula** `e_N = S^N e_0 + ∑_{n<N} S^(N-1-n) τ_n`;
* `error_le`: **stability ⇒ error bound**. If `‖S^k x‖ ≤ C ‖x‖` for `k ≤ N`, then
  `‖e_N‖ ≤ C ‖e_0‖ + C ∑_{n<N} ‖τ_n‖`;
* `convergence`: with consistency `‖τ_n‖ ≤ Δt · ε` and `N Δt ≤ T`,
  `‖e_N‖ ≤ C ‖e_0‖ + C T ε`, so errors of order `p` locally (`ε = O(Δtᵖ)`) are of order `p`
  globally;
* `pow_le_exp`, `stable_of_near_contraction`: the **Kreiss-type sufficient condition**
  `‖S x‖ ≤ (1 + L Δt) ‖x‖` gives stability with `C = exp(L T)` on `N Δt ≤ T`.

## References

* P. D. Lax and R. D. Richtmyer, *Survey of the stability of linear finite difference
  equations*, Comm. Pure Appl. Math. 9 (1956).
* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  §9.5 (SIAM, 2007).
-/

open Finset

namespace LaxRichtmyer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : E →L[ℝ] E)

/-- The error sequence `e_{n+1} = S e_n + τ_n`. -/
def err (e₀ : E) (τ : ℕ → E) : ℕ → E
  | 0 => e₀
  | n + 1 => S (err e₀ τ n) + τ n

/-- **The discrete Duhamel formula**. -/
theorem duhamel (e₀ : E) (τ : ℕ → E) (N : ℕ) :
    err S e₀ τ N = (S ^ N) e₀ + ∑ n ∈ range N, (S ^ (N - 1 - n)) (τ n) := by
  induction N with
  | zero => simp [err]
  | succ N ih =>
    rw [err, ih, map_add, sum_range_succ, map_sum]
    have h1 : S ((S ^ N) e₀) = (S ^ (N + 1)) e₀ := by
      rw [pow_succ', mul_apply_eq_comp]
    have h2 : ∀ n ∈ range N, S ((S ^ (N - 1 - n)) (τ n)) = (S ^ (N + 1 - 1 - n)) (τ n) := by
      intro n hn
      rw [mem_range] at hn
      rw [← mul_apply_eq_comp, ← pow_succ']
      congr 2
      omega
    rw [h1, sum_congr rfl h2]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_apply_eq_self]
    abel

/-- **Stability gives an error bound**. -/
theorem error_le {C : ℝ} {N : ℕ} (hstab : ∀ k ≤ N, ∀ x, ‖(S ^ k) x‖ ≤ C * ‖x‖) (e₀ : E)
    (τ : ℕ → E) : ‖err S e₀ τ N‖ ≤ C * ‖e₀‖ + C * ∑ n ∈ range N, ‖τ n‖ := by
  rw [duhamel, mul_sum]
  refine (norm_add_le _ _).trans (add_le_add (hstab N le_rfl e₀) ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  exact hstab _ (by omega) _

/-- **Stability and consistency give convergence**. -/
theorem convergence {C Δt ε T : ℝ} {N : ℕ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hstab : ∀ k ≤ N, ∀ x, ‖(S ^ k) x‖ ≤ C * ‖x‖) (e₀ : E) (τ : ℕ → E)
    (hcons : ∀ n < N, ‖τ n‖ ≤ Δt * ε) (hT : N * Δt ≤ T) :
    ‖err S e₀ τ N‖ ≤ C * ‖e₀‖ + C * (T * ε) := by
  refine (error_le S hstab e₀ τ).trans (add_le_add_right ?_ _)
  refine mul_le_mul_of_nonneg_left ?_ hC
  calc ∑ n ∈ range N, ‖τ n‖ ≤ ∑ _n ∈ range N, Δt * ε :=
        sum_le_sum fun n hn => hcons n (mem_range.1 hn)
    _ = (N * Δt) * ε := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ T * ε := mul_le_mul_of_nonneg_right hT hε

/-- `‖S^k x‖ ≤ q^k ‖x‖` from `‖S x‖ ≤ q ‖x‖`. -/
theorem pow_apply_le {q : ℝ} (hq : 0 ≤ q) (hS : ∀ x, ‖S x‖ ≤ q * ‖x‖) (k : ℕ) (x : E) :
    ‖(S ^ k) x‖ ≤ q ^ k * ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ']
    calc ‖S ((S ^ k) x)‖ ≤ q * ‖(S ^ k) x‖ := hS _
      _ ≤ q * (q ^ k * ‖x‖) := mul_le_mul_of_nonneg_left ih hq
      _ = q * q ^ k * ‖x‖ := by ring

theorem pow_le_exp {L Δt : ℝ} (hL : 0 ≤ L * Δt) (k : ℕ) :
    (1 + L * Δt) ^ k ≤ Real.exp (L * (k * Δt)) := by
  have h1 : 1 + L * Δt ≤ Real.exp (L * Δt) := by
    have := Real.add_one_le_exp (L * Δt); linarith
  calc (1 + L * Δt) ^ k ≤ Real.exp (L * Δt) ^ k :=
        pow_le_pow_left₀ (by linarith) h1 k
    _ = Real.exp (L * (k * Δt)) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- **A near-contraction is stable**: `‖S x‖ ≤ (1 + L Δt) ‖x‖` gives
`‖S^k x‖ ≤ exp(L T) ‖x‖` for `k ≤ N`, `N Δt ≤ T`. -/
theorem stable_of_near_contraction {L Δt T : ℝ} {N : ℕ} (hL : 0 ≤ L) (hΔt : 0 ≤ Δt)
    (hS : ∀ x, ‖S x‖ ≤ (1 + L * Δt) * ‖x‖) (hT : N * Δt ≤ T) :
    ∀ k ≤ N, ∀ x, ‖(S ^ k) x‖ ≤ Real.exp (L * T) * ‖x‖ := by
  intro k hk x
  have hLΔ : 0 ≤ L * Δt := mul_nonneg hL hΔt
  refine (pow_apply_le S (by linarith) hS k x).trans
    (mul_le_mul_of_nonneg_right ((pow_le_exp hLΔ k).trans ?_) (norm_nonneg x))
  apply Real.exp_le_exp.2
  apply mul_le_mul_of_nonneg_left _ hL
  have : (k : ℝ) ≤ N := by exact_mod_cast hk
  nlinarith

/-- **Convergence of a near-contractive consistent scheme**. -/
theorem convergence_of_near_contraction {L Δt ε T : ℝ} {N : ℕ} (hL : 0 ≤ L) (hΔt : 0 ≤ Δt)
    (hε : 0 ≤ ε) (hS : ∀ x, ‖S x‖ ≤ (1 + L * Δt) * ‖x‖) (hT : N * Δt ≤ T) (e₀ : E)
    (τ : ℕ → E) (hcons : ∀ n < N, ‖τ n‖ ≤ Δt * ε) :
    ‖err S e₀ τ N‖ ≤ Real.exp (L * T) * (‖e₀‖ + T * ε) := by
  rw [mul_add]
  exact convergence S (Real.exp_pos _).le hε
    (stable_of_near_contraction S hL hΔt hS hT) e₀ τ hcons hT

end LaxRichtmyer
