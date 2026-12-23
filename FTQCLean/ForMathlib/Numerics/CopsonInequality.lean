/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Copson's inequality

For real `a₀, …, a_{N-1}` (of any sign), with tails `Bₙ = ∑_{n ≤ k < N} aₖ / (k + 1)`,

* `copson`: `∑_{n < N} Bₙ² ≤ 4 ∑_{n < N} aₙ²`.

This is the dual of Hardy's inequality (`FTQCLean.ForMathlib.Numerics.HardyInequality`), and the
constant `4` is sharp. The proof is Abel summation, `∑ Bₙ² = ∑ aₙ (Bₙ + B_{n+1})`, followed by
Cauchy–Schwarz.

## References
* E. T. Copson, *Note on series of positive terms*, J. London Math. Soc. 2 (1927).
-/

open Finset

namespace Copson

/-- Abel summation: `∑_{n < N} (n + 1)(cₙ - c_{n+1}) = ∑_{n < N} cₙ - N c_N`. -/
theorem abel (c : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, ((n : ℝ) + 1) * (c n - c (n + 1)) = ∑ n ∈ range N, c n - N * c N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, sum_range_succ, ih]; push_cast; ring

/-- The tail `Bₙ = ∑_{n ≤ k < N} aₖ / (k + 1)`. -/
noncomputable def B (a : ℕ → ℝ) (N n : ℕ) : ℝ := ∑ k ∈ Ico n N, a k / (k + 1)

theorem B_sub (a : ℕ → ℝ) {N n : ℕ} (hn : n < N) : B a N n - B a N (n + 1) = a n / (n + 1) := by
  simp only [B]
  rw [sum_eq_sum_Ico_succ_bot hn]
  ring

theorem B_self (a : ℕ → ℝ) (N : ℕ) : B a N N = 0 := by simp [B]

/-- **Copson's inequality**: `∑_{n < N} Bₙ² ≤ 4 ∑_{n < N} aₙ²`. -/
theorem copson (a : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ range N, B a N n ^ 2 ≤ 4 * ∑ n ∈ range N, a n ^ 2 := by
  set T := ∑ n ∈ range N, B a N n ^ 2
  set A := ∑ n ∈ range N, a n ^ 2
  have hkey : T = ∑ n ∈ range N, a n * B a N n + ∑ n ∈ range N, a n * B a N (n + 1) := by
    have h := abel (fun n => B a N n ^ 2) N
    simp only [B_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero] at h
    refine h.symm.trans ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hnN := mem_range.mp hn
    have hs := B_sub a hnN
    have : a n = ((n : ℝ) + 1) * (B a N n - B a N (n + 1)) := by
      rw [hs]; field_simp
    rw [this]; ring
  have hX : (∑ n ∈ range N, a n * B a N n) ^ 2 ≤ A * T := sum_mul_sq_le_sq_mul_sq _ _ _
  have hshift : ∑ n ∈ range N, B a N (n + 1) ^ 2 ≤ T := by
    rcases N.eq_zero_or_pos with rfl | hN
    · simp [T]
    have e1 : ∑ n ∈ range N, B a N (n + 1) ^ 2 + B a N 0 ^ 2 = T + B a N N ^ 2 := by
      have h1 := sum_range_succ' (fun n => B a N n ^ 2) N
      have h2 := sum_range_succ (fun n => B a N n ^ 2) N
      linarith
    rw [B_self] at e1
    nlinarith [sq_nonneg (B a N 0)]
  have hY : (∑ n ∈ range N, a n * B a N (n + 1)) ^ 2 ≤ A * T :=
    (sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_left hshift (sum_nonneg fun n _ => sq_nonneg _))
  have hT0 : 0 ≤ T := sum_nonneg fun n _ => sq_nonneg _
  have hA0 : 0 ≤ A := sum_nonneg fun n _ => sq_nonneg _
  set X := ∑ n ∈ range N, a n * B a N n
  set Y := ∑ n ∈ range N, a n * B a N (n + 1)
  rcases hT0.lt_or_eq with hTpos | hT
  · have : T * T ≤ 4 * A * T := by nlinarith [sq_nonneg (X - Y)]
    nlinarith
  · rw [← hT]; linarith

end Copson
