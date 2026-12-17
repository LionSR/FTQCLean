/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Kantorovich inequality and steepest descent

**Kantorovich inequality** (`kantorovich`). Let `0 < m ≤ λᵢ ≤ M` and `wᵢ ≥ 0`. Then

  `4 M m (∑ wᵢ λᵢ)(∑ wᵢ / λᵢ) ≤ (M + m)² (∑ wᵢ)²`.

In eigencoordinates of a positive definite `A` with spectrum in `[m, M]`, this is
`⟪A x, x⟫ ⟪A⁻¹ x, x⟫ ≤ (M + m)² / (4 M m) ‖x‖⁴`.

**Steepest descent with exact line search** on the quadratic `f(x) = ½ ∑ λᵢ xᵢ²`
(the eigenbasis form of `½ xᵀ A x`, shifted so that the minimiser is `0`).  The gradient is
`gᵢ = λᵢ xᵢ`, the exact step is `α = ‖g‖² / gᵀ A g`, and

* `f_step`: `f(x - α g) = ½ (xᵀAx - (gᵀg)² / gᵀAg)`;
* `f_step_le`: `f(x - α g) ≤ ((M - m)/(M + m))² f(x)`, i.e. the rate `((κ - 1)/(κ + 1))²`
  with `κ = M/m`;
* `f_iterate_le`: after `k` steps, `f ≤ ((M - m)/(M + m))^(2k) f(x₀)`.

## References

* L. V. Kantorovich, *Functional analysis and applied mathematics*, Uspekhi Mat. Nauk 3
  (1948).
* J. Nocedal and S. J. Wright, *Numerical Optimization* (2nd ed., 2006), Thm. 3.3.
-/

open Finset

namespace Kantorovich

variable {ι : Type*} [Fintype ι]

/-- **Kantorovich inequality.** -/
theorem kantorovich {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (lam w : ι → ℝ)
    (hl : ∀ i, m ≤ lam i ∧ lam i ≤ M) (hw : ∀ i, 0 ≤ w i) :
    4 * M * m * ((∑ i, w i * lam i) * ∑ i, w i / lam i) ≤ (M + m) ^ 2 * (∑ i, w i) ^ 2 := by
  set A := ∑ i, w i * lam i
  set B := ∑ i, w i / lam i
  have hpt : ∀ i, w i * lam i + M * m * (w i / lam i) ≤ (M + m) * w i := fun i => by
    have hli : 0 < lam i := hm.trans_le (hl i).1
    have h1 : lam i + M * m / lam i ≤ M + m := by
      rw [← sub_nonneg]
      have : M + m - (lam i + M * m / lam i) = (M - lam i) * (lam i - m) / lam i := by
        field_simp; ring
      rw [this]
      exact div_nonneg (mul_nonneg (by linarith [(hl i).2]) (by linarith [(hl i).1])) hli.le
    have := mul_le_mul_of_nonneg_left h1 (hw i)
    calc w i * lam i + M * m * (w i / lam i) = w i * (lam i + M * m / lam i) := by ring
      _ ≤ w i * (M + m) := this
      _ = (M + m) * w i := by ring
  have hsum : A + M * m * B ≤ (M + m) * ∑ i, w i := by
    simp only [A, B, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => hpt i
  have hA : 0 ≤ A := sum_nonneg fun i _ => mul_nonneg (hw i) (hm.le.trans (hl i).1)
  have hB : 0 ≤ B := sum_nonneg fun i _ => div_nonneg (hw i) (hm.le.trans (hl i).1)
  have hMm : 0 ≤ M * m := mul_nonneg (by linarith) hm.le
  have hsq : (A + M * m * B) ^ 2 ≤ ((M + m) * ∑ i, w i) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum 2
  calc 4 * M * m * (A * B) = (A + M * m * B) ^ 2 - (A - M * m * B) ^ 2 := by ring
    _ ≤ (A + M * m * B) ^ 2 := by linarith [sq_nonneg (A - M * m * B)]
    _ ≤ ((M + m) * ∑ i, w i) ^ 2 := hsq
    _ = (M + m) ^ 2 * (∑ i, w i) ^ 2 := by ring

/-! ### Steepest descent on a quadratic -/

/-- The quadratic `f(x) = ½ ∑ λᵢ xᵢ²`. -/
noncomputable def f (lam x : ι → ℝ) : ℝ := (∑ i, lam i * x i ^ 2) / 2

/-- The exact line-search step size `‖g‖² / gᵀ A g` for the gradient `gᵢ = λᵢ xᵢ`. -/
noncomputable def stepSize (lam x : ι → ℝ) : ℝ :=
  (∑ i, lam i ^ 2 * x i ^ 2) / ∑ i, lam i ^ 3 * x i ^ 2

/-- One steepest-descent step with exact line search. -/
noncomputable def step (lam x : ι → ℝ) : ι → ℝ :=
  fun i => x i - stepSize lam x * (lam i * x i)

/-- The value after an exact line-search step: `f(x⁺) = ½ (K - G² / H)` with
`K = ∑ λ x²`, `G = ∑ λ² x²`, `H = ∑ λ³ x²`. -/
theorem f_step (lam x : ι → ℝ) :
    f lam (step lam x) = ((∑ i, lam i * x i ^ 2) -
      (∑ i, lam i ^ 2 * x i ^ 2) ^ 2 / ∑ i, lam i ^ 3 * x i ^ 2) / 2 := by
  set K := ∑ i, lam i * x i ^ 2
  set G := ∑ i, lam i ^ 2 * x i ^ 2
  set H := ∑ i, lam i ^ 3 * x i ^ 2
  set α := stepSize lam x
  have hα : α = G / H := rfl
  have hexp : ∑ i, lam i * (x i - α * (lam i * x i)) ^ 2 = K - 2 * α * G + α ^ 2 * H := by
    simp only [K, G, H, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [f, step]
  rw [hexp]
  congr 1
  by_cases hH : H = 0
  · rw [hα, hH]; simp
  · rw [hα]; field_simp; ring

/-- **Steepest descent rate.**  With spectrum in `[m, M]`, `0 < m`, one exact line-search
step contracts `f` by `((M - m) / (M + m))²`. -/
theorem f_step_le {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (lam : ι → ℝ)
    (hl : ∀ i, m ≤ lam i ∧ lam i ≤ M) (x : ι → ℝ) :
    f lam (step lam x) ≤ ((M - m) / (M + m)) ^ 2 * f lam x := by
  set K := ∑ i, lam i * x i ^ 2
  set G := ∑ i, lam i ^ 2 * x i ^ 2
  set H := ∑ i, lam i ^ 3 * x i ^ 2
  have hpos : ∀ i, 0 < lam i := fun i => hm.trans_le (hl i).1
  have hkan := kantorovich hm hmM lam (fun i => lam i ^ 2 * x i ^ 2) hl
    (fun i => by positivity)
  have hA : ∑ i, lam i ^ 2 * x i ^ 2 * lam i = H :=
    sum_congr rfl fun i _ => by ring
  have hB : ∑ i, lam i ^ 2 * x i ^ 2 / lam i = K :=
    sum_congr rfl fun i _ => by field_simp [(hpos i).ne']
  rw [hA, hB] at hkan
  have hK : 0 ≤ K := sum_nonneg fun i _ => by have := hpos i; positivity
  have hMm : 0 < M + m := by linarith
  rw [f_step]
  change (K - G ^ 2 / H) / 2 ≤ _ * (K / 2)
  rcases (sum_nonneg fun i _ => by have := hpos i; positivity : 0 ≤ H).eq_or_lt with hH | hH
  · -- `H = 0` forces `x = 0`.
    have hx : ∀ i, x i = 0 := fun i => by
      have h0 := (sum_eq_zero_iff_of_nonneg fun j _ => by have := hpos j; positivity).1
        hH.symm i (mem_univ i)
      have := hpos i
      have : x i ^ 2 = 0 := by
        rcases mul_eq_zero.1 h0 with h | h
        · exact absurd h (by positivity)
        · exact h
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    simp [K, G, H, hx]
  · rw [div_pow, div_le_iff₀ two_pos, sub_le_iff_le_add]
    have key : ((M - m) ^ 2 / (M + m) ^ 2 * (K / 2) * 2) =
        K - 4 * M * m * K / (M + m) ^ 2 := by field_simp; ring
    rw [key]
    have h1 : 4 * M * m * K / (M + m) ^ 2 ≤ G ^ 2 / H := by
      rw [div_le_div_iff₀ (by positivity) hH]; linarith
    linarith

/-- After `k` exact line-search steps, `f ≤ ((M - m)/(M + m))^(2k) f(x₀)`. -/
theorem f_iterate_le {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (lam : ι → ℝ)
    (hl : ∀ i, m ≤ lam i ∧ lam i ≤ M) (x : ι → ℝ) (k : ℕ) :
    f lam ((step lam)^[k] x) ≤ ((M - m) / (M + m)) ^ (2 * k) * f lam x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_mul, pow_succ, ← pow_mul]
    calc f lam (step lam ((step lam)^[k] x))
        ≤ ((M - m) / (M + m)) ^ 2 * f lam ((step lam)^[k] x) := f_step_le hm hmM lam hl _
      _ ≤ ((M - m) / (M + m)) ^ 2 * (((M - m) / (M + m)) ^ (2 * k) * f lam x) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = ((M - m) / (M + m)) ^ (2 * k) * ((M - m) / (M + m)) ^ 2 * f lam x := by ring

end Kantorovich
