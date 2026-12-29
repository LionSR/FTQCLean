/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Algebra.SpacedNodes
import FTQCLean.ForMathlib.Algebra.NodalDerivative
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Dist

/-!
# The quadratic grid

For the grid `x i = L i²`, barycentric weights normalized at zero are
bounded by two. The maximum reciprocal distance row sum is at most
`4 / L`. Both estimates are uniform in the table size.
-/

open Finset

namespace Lagrange

variable {d : ℕ} {L : ℝ}

private theorem prod_dist (i : Fin (d + 1)) :
    (∏ j ∈ univ.erase i, Nat.dist i.val j.val) =
      i.val.factorial * (d - i.val).factorial := by
  let f (j : ℕ) := if j = i.val then 1 else Nat.dist i.val j
  have h : (∏ j ∈ univ.erase i, Nat.dist i.val j.val) =
      ∏ j : Fin (d + 1), f j.val := by
    rw [← mul_prod_erase _ _ (mem_univ i), show f i.val = 1 by simp [f], one_mul]
    exact prod_congr rfl fun j hj => (ite_eq_right
      (show j.val ≠ i.val from mt Fin.ext (mem_erase.mp hj).1)).symm
  rw [h, Fin.prod_univ_eq_prod_range, congrArg (fun m => ∏ j ∈ range m, f j)
    (show d + 1 = i.val + (d - i.val + 1) by omega),
    prod_range_add, prod_range_succ' (fun j => f (i.val + j)), Nat.add_zero i.val,
    show f i.val = 1 by simp [f], mul_one]
  congr 1
  · rw [← Nat.descFactorial_self i.val, Nat.descFactorial_eq_prod_range]
    refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    exact (ite_eq_right hj'.ne).trans (Nat.dist_eq_sub_of_le_right hj'.le)
  · rw [← prod_range_add_one_eq_factorial]
    refine prod_congr rfl fun j _ => ?_
    simp [f, Nat.dist_eq_sub_of_le (Nat.le_add_right i.val (j + 1))]

private theorem prod_add {i : Fin (d + 1)} (hi : i ≠ 0) :
    2 * (∏ j ∈ univ.erase i, (i.val + j.val)) = (i.val + 1).ascFactorial d := by
  apply Nat.mul_left_cancel (show 0 < i.val from Nat.pos_of_ne_zero (fun h => hi (Fin.ext h)))
  rw [← mul_assoc, mul_two, mul_prod_erase univ (fun j => i.val + j.val) (mem_univ i),
    Fin.prod_univ_eq_prod_range (fun j => i.val + j), prod_range_succ',
    Nat.add_zero i.val, Nat.ascFactorial_eq_prod_range, mul_comm i.val]
  exact congrArg (· * i.val) (prod_congr rfl fun _ _ => by omega)

private theorem factorial_logconvex (i : Fin (d + 1)) :
    d.factorial ^ 2 ≤ (d - i.val).factorial * (i.val + d).factorial := by
  have h := Nat.ascFactorial_le i.val (Nat.succ_le_succ (Nat.sub_le d i.val))
  have he := Nat.mul_le_mul_left (d - i.val).factorial h
  rw [Nat.factorial_mul_ascFactorial, Nat.sub_add_cancel (by omega)] at he
  rw [pow_two, Nat.add_comm i.val, ← Nat.factorial_mul_ascFactorial, ← mul_assoc,
    mul_right_comm]
  exact Nat.mul_le_mul_right _ he

private theorem abs_cast_sub (i j : ℕ) :
    |(i : ℝ) - j| = Nat.dist i j := by
  rcases le_total i j with h | h
  · rw [abs_sub_comm, Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast h)

/-- Quadratic interpolation nodes starting at zero. -/
noncomputable def squares (d : ℕ) (L : ℝ) (i : Fin (d + 1)) := L * (i.val : ℝ) ^ 2

theorem squares_strictMono (hL : 0 < L) : StrictMono (squares d L) := by
  intro i j hij
  have he : (i.val : ℝ) < j.val := by exact_mod_cast Fin.lt_def.mp hij
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ he (by positivity) (by decide)) hL

private theorem abs_square_prod (hL : 0 < L) (i : Fin (d + 1)) :
    |∏ j ∈ univ.erase i, (squares d L i - squares d L j)| =
      L ^ d * (↑(i.val.factorial * (d - i.val).factorial *
        ∏ j ∈ univ.erase i, (i.val + j.val)) : ℝ) := by
  have he (j : Fin (d + 1)) :
      |squares d L i - squares d L j| =
      L * ((Nat.dist i.val j.val : ℝ) * (i.val + j.val)) := by
    rw [squares, squares, ← mul_sub, abs_mul, abs_of_pos hL, sq_sub_sq, abs_mul,
      abs_of_nonneg (by positivity), abs_cast_sub, mul_comm ((i.val : ℝ) + j.val)]
  rw [← prod_dist i]
  simp only [Nat.add_sub_cancel, abs_prod, he, prod_mul_distrib, prod_const,
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_prod, Nat.cast_add]

/-- Uniform bound on the barycentric weights relative to the endpoint. -/
theorem normalizedWeight_squares_le_two (hL : 0 < L) (i : Fin (d + 1)) :
    |normalizedWeight (squares d L) 0 i| ≤ 2 := by
  have hx := (squares_strictMono (d := d) hL).injective
  by_cases hi : i = 0
  · rw [hi, normalizedWeight_self hx]
    norm_num
  have h := nodalWeight_ne_zero hx.injOn (mem_univ i)
  simp only [nodalWeight, prod_inv_distrib, ne_eq, inv_eq_zero] at h
  rw [normalizedWeight, nodalWeight, nodalWeight, prod_inv_distrib, prod_inv_distrib,
    inv_div_inv, abs_div, div_le_iff₀ (abs_pos.mpr h), abs_square_prod hL, abs_square_prod hL,
    mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he := prod_dist (0 : Fin (d + 1))
  simp only [Fin.val_zero, Nat.dist_zero_left, Nat.factorial_zero, one_mul, Nat.sub_zero] at he
  simp only [Fin.val_zero, Nat.factorial_zero, one_mul, Nat.sub_zero, Nat.zero_add, he]
  have heq : 2 * (i.val.factorial * (d - i.val).factorial *
      ∏ j ∈ univ.erase i, (i.val + j.val)) =
      (d - i.val).factorial * (i.val + d).factorial := by
    rw [← Nat.factorial_mul_ascFactorial i.val d, ← prod_add hi]
    ring
  exact_mod_cast (show d.factorial * d.factorial ≤ _ by
    rw [heq, ← pow_two]
    exact factorial_logconvex i)

/-- The reciprocal row sum is independent of the number of samples. -/
theorem sum_inv_squares_sub_le (hL : 0 < L) (i : Fin (d + 1)) :
    ∑ j ∈ univ.erase i, 1 / |squares d L i - squares d L j| ≤ 4 / L := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (sum_offsets i) hL.le)
  rw [Finset.sum_div]
  refine sum_le_sum fun j hj => ?_
  have hn : (j.val : ℝ) ≠ i.val := by
    exact_mod_cast (show j.val ≠ i.val from mt Fin.ext (mem_erase.mp hj).1)
  rw [← div_mul_eq_div_div, squares, squares, ← mul_sub, abs_mul, abs_of_pos hL]
  have hh : ((j.val : ℝ) - i.val) ^ 2 ≤ |(i.val : ℝ) ^ 2 - (j.val : ℝ) ^ 2| := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity), abs_sub_comm,
      ← sq_abs ((j.val : ℝ) - i.val), pow_two]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val, Nat.cast_nonneg (α := ℝ) j.val]
  rw [mul_comm _ L]
  exact one_div_le_one_div_of_le (mul_pos hL (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))
    (mul_le_mul_of_nonneg_left hh hL.le)

end Lagrange
