/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Growth of bounded polynomials on an integer grid

By Gregory–Newton interpolation a real polynomial bounded by one
on the first `d+1` integers grows at most as `3^j` thereafter. Applying
this separately on each residue class modulo `2D` extends a uniform
bound on a short grid to an exponential envelope on the half-line.
-/

open Finset

namespace Polynomial

private theorem abs_diff_iter (p : Polynomial ℝ) (k : ℕ)
    (h : ∀ i : ℕ, i ≤ k → |p.eval (i : ℝ)| ≤ 1) :
    |(fwdDiff 1)^[k] p.eval 0| ≤ (2 : ℝ) ^ k := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (k + 1), (k.choose i : ℝ) := by
      refine sum_le_sum fun i hi => ?_
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        Nat.abs_cast, nsmul_one, zero_add]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (h _ (Nat.le_of_lt_succ (mem_range.mp hi)))
    _ = _ := by exact_mod_cast Nat.sum_range_choose k

/-- Exponential envelope from a consecutive bounded grid. -/
theorem abs_eval_nat_le_pow_three {p : Polynomial ℝ}
    (h : ∀ i : ℕ, i ≤ p.natDegree → |p.eval (i : ℝ)| ≤ 1) (n : ℕ) :
    |p.eval (n : ℝ)| ≤ (3 : ℝ) ^ n := by
  have ht (k : ℕ) : |(fwdDiff 1)^[k] p.eval 0| ≤ (2 : ℝ) ^ k := by
    by_cases hk : k ≤ p.natDegree
    · exact abs_diff_iter p k fun i hi => h i (hi.trans hk)
    · rw [fwdDiff_iter_eq_zero_of_degree_lt (lt_of_not_ge hk), Pi.zero_apply, abs_zero]
      positivity
  have he := shift_eq_sum_fwdDiff_iter (1 : ℝ) p.eval n 0
  rw [nsmul_one, zero_add] at he
  rw [he, show (3 : ℝ) = 2 + 1 by norm_num, add_pow]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [nsmul_eq_mul, abs_mul, Nat.abs_cast, one_pow, mul_one, mul_comm (2 ^ i)]
  exact mul_le_mul_of_nonneg_left (ht i) (Nat.cast_nonneg _)

/-- A degree-`d` polynomial of absolute value at most one at integers
`1,…,2D(d+1)` has absolute value at most `2^⌊j/D⌋` at every positive
integer `j`. No restriction is placed on its value at zero. -/
theorem abs_eval_nat_le_pow_two_div {D d : ℕ} (hD : 0 < D)
    {p : Polynomial ℝ} (hd : p.natDegree ≤ d)
    (h : ∀ i : ℕ, 0 < i → i ≤ 2 * D * (d + 1) → |p.eval (i : ℝ)| ≤ 1)
    {j : ℕ} (hj : 0 < j) :
    |p.eval (j : ℝ)| ≤ (2 : ℝ) ^ (j / D) := by
  let L := 2 * D
  let r := (j - 1) % L + 1
  let n := (j - 1) / L
  let q := p.comp (C (r : ℝ) + C (L : ℝ) * X)
  have hL : 0 < L := by unfold L; omega
  have hr : r ≤ L := Nat.mod_lt _ hL
  have hdeg : q.natDegree ≤ d := by
    have h₀ : (C (r : ℝ) + C (L : ℝ) * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans
        natDegree_X.le))
    unfold q
    rw [natDegree_comp]
    exact (Nat.mul_le_mul hd h₀).trans (by simp)
  have he (i : ℕ) : q.eval (i : ℝ) = p.eval ((↑(r + L * i) : ℝ)) := by
    simp only [q, eval_comp, eval_add, eval_mul, eval_C, eval_X, Nat.cast_add, Nat.cast_mul]
  have hq (i : ℕ) (hi : i ≤ q.natDegree) : |q.eval (i : ℝ)| ≤ 1 := by
    rw [he]
    refine h _ (by unfold r; omega) ?_
    change r + L * i ≤ L * (d + 1)
    rw [mul_add, mul_one, add_comm (L * d)]
    exact Nat.add_le_add hr (Nat.mul_le_mul_left L (hi.trans hdeg))
  have hj' : r + L * n = j := by
    unfold r n
    have := Nat.mod_add_div (j - 1) L
    omega
  have hc : 2 * n ≤ j / D := by
    rw [Nat.le_div_iff_mul_le hD, mul_right_comm]
    change L * n ≤ j
    omega
  have hm := abs_eval_nat_le_pow_three hq n
  rw [he, hj'] at hm
  refine hm.trans (le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc))
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

end Polynomial
