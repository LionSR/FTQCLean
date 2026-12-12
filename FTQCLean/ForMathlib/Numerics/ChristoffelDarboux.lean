/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The Christoffel–Darboux formula for three-term recurrences

Let `p₀ = 1`, `p₁ = X - α₀` and `p_{k+2} = (X - α_{k+1}) p_{k+1} - β_{k+1} p_k` (the monic
orthogonal polynomials of any positive measure satisfy such a recurrence with `β > 0`), and
let `γₙ = β₁ ⋯ βₙ`.

* `christoffel_darboux` : for `βₖ ≠ 0`,
  `(x - y) ∑_{k ≤ n} pₖ(x) pₖ(y) / γₖ = (p_{n+1}(x) pₙ(y) - pₙ(x) p_{n+1}(y)) / γₙ`;
* `confluent` : `p_{n+1}'(x) pₙ(x) - pₙ'(x) p_{n+1}(x) = γₙ ∑_{k ≤ n} pₖ(x)² / γₖ`;
* `wronskian_pos` : if all `βₖ > 0` this is positive;
* `not_common_root` : then consecutive `pₙ, p_{n+1}` have no common root;
* `derivative_ne_zero_of_root` : every root of `p_{n+1}` is simple, and
  `p_{n+1}'(r) pₙ(r) > 0` there (the root-interlacing sign condition).
-/

open Polynomial Finset

namespace ChristoffelDarboux

variable (α β : ℕ → ℝ)

/-- The monic polynomials defined by the three-term recurrence. -/
noncomputable def p : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X - C (α 0)
  | k + 2 => (X - C (α (k + 1))) * p (k + 1) - C (β (k + 1)) * p k

/-- `γₙ = β₁ ⋯ βₙ`. -/
noncomputable def γ (n : ℕ) : ℝ := ∏ i ∈ range n, β (i + 1)

theorem p_succ_succ (k : ℕ) :
    p α β (k + 2) = (X - C (α (k + 1))) * p α β (k + 1) - C (β (k + 1)) * p α β k := rfl

theorem γ_succ (n : ℕ) : γ β (n + 1) = γ β n * β (n + 1) := prod_range_succ _ _

theorem eval_p_succ_succ (k : ℕ) (x : ℝ) :
    (p α β (k + 2)).eval x =
      (x - α (k + 1)) * (p α β (k + 1)).eval x - β (k + 1) * (p α β k).eval x := by
  simp [p_succ_succ]

theorem γ_ne_zero {β : ℕ → ℝ} (hβ : ∀ k, β (k + 1) ≠ 0) (n : ℕ) : γ β n ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ => hβ i

theorem γ_pos {β : ℕ → ℝ} (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) : 0 < γ β n :=
  prod_pos fun i _ => hβ i

/-- The Christoffel–Darboux numerator `p_{n+1}(x) pₙ(y) - pₙ(x) p_{n+1}(y)`. -/
noncomputable def A (n : ℕ) (x y : ℝ) : ℝ :=
  (p α β (n + 1)).eval x * (p α β n).eval y - (p α β n).eval x * (p α β (n + 1)).eval y

theorem A_succ (n : ℕ) (x y : ℝ) :
    A α β (n + 1) x y =
      (x - y) * (p α β (n + 1)).eval x * (p α β (n + 1)).eval y + β (n + 1) * A α β n x y := by
  simp only [A, eval_p_succ_succ]
  ring

/-- **The Christoffel–Darboux formula.** -/
theorem christoffel_darboux (hβ : ∀ k, β (k + 1) ≠ 0) (n : ℕ) (x y : ℝ) :
    (x - y) * ∑ k ∈ range (n + 1), (p α β k).eval x * (p α β k).eval y / γ β k =
      A α β n x y / γ β n := by
  induction n with
  | zero => simp [A, p, γ]
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, A_succ, γ_succ]
    have h1 := γ_ne_zero hβ n
    have h2 := hβ n
    field_simp
    ring

/-- The Wronskian-type expression `p_{n+1}' pₙ - pₙ' p_{n+1}` at `x`. -/
noncomputable def D (n : ℕ) (x : ℝ) : ℝ :=
  (derivative (p α β (n + 1))).eval x * (p α β n).eval x -
    (derivative (p α β n)).eval x * (p α β (n + 1)).eval x

theorem D_succ (n : ℕ) (x : ℝ) :
    D α β (n + 1) x = (p α β (n + 1)).eval x ^ 2 + β (n + 1) * D α β n x := by
  simp only [D, p_succ_succ, derivative_sub, derivative_mul, derivative_X, derivative_C,
    eval_sub, eval_add, eval_mul, eval_X, eval_C, eval_zero, zero_mul, sub_zero, one_mul]
  ring

theorem D_zero (x : ℝ) : D α β 0 x = 1 := by
  simp [D, p]

/-- **The confluent Christoffel–Darboux formula.** -/
theorem confluent (hβ : ∀ k, β (k + 1) ≠ 0) (n : ℕ) (x : ℝ) :
    D α β n x = γ β n * ∑ k ∈ range (n + 1), (p α β k).eval x ^ 2 / γ β k := by
  induction n with
  | zero => simp [D_zero, γ, p]
  | succ n ih =>
    rw [D_succ, ih, sum_range_succ _ (n + 1), γ_succ]
    have h1 := γ_ne_zero hβ n
    have h2 := hβ n
    field_simp
    ring

/-- With `βₖ > 0` the Wronskian is positive. -/
theorem wronskian_pos (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) (x : ℝ) : 0 < D α β n x := by
  rw [confluent α β (fun k => (hβ k).ne') n x]
  refine mul_pos (γ_pos hβ n) ?_
  rw [sum_range_succ']
  have h0 : (p α β 0).eval x ^ 2 / γ β 0 = 1 := by simp [p, γ]
  rw [h0]
  have : 0 ≤ ∑ k ∈ range n, (p α β (k + 1)).eval x ^ 2 / γ β (k + 1) :=
    sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (γ_pos hβ _).le
  linarith

/-- Consecutive polynomials have no common root. -/
theorem not_common_root (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) {r : ℝ}
    (hn : (p α β n).eval r = 0) : (p α β (n + 1)).eval r ≠ 0 := by
  intro h
  have := wronskian_pos α β hβ n r
  simp [D, hn, h] at this

/-- At a root `r` of `p_{n+1}`, `p_{n+1}'(r) pₙ(r) > 0`; in particular the root is simple. -/
theorem derivative_mul_pos_of_root (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) {r : ℝ}
    (hr : (p α β (n + 1)).eval r = 0) :
    0 < (derivative (p α β (n + 1))).eval r * (p α β n).eval r := by
  have := wronskian_pos α β hβ n r
  simpa [D, hr] using this

/-- Every root of `p_{n+1}` is simple. -/
theorem derivative_ne_zero_of_root (hβ : ∀ k, 0 < β (k + 1)) (n : ℕ) {r : ℝ}
    (hr : (p α β (n + 1)).eval r = 0) : (derivative (p α β (n + 1))).eval r ≠ 0 := by
  intro h
  have := derivative_mul_pos_of_root α β hβ n hr
  rw [h, zero_mul] at this
  exact lt_irrefl _ this

end ChristoffelDarboux
