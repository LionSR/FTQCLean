/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Basic

/-!
# Extrapolation from a finite set of nodes

Write evaluation at zero as a signed combination of evaluations at
the prescribed nodes. The total positive mass is precisely the largest
possible value at zero of a polynomial bounded between zero and one
on these nodes, with degree less than the number of nodes.
-/

open Finset Polynomial

namespace Lagrange

variable {α K : Type*} [Fintype α] [DecidableEq α] [Field K]

/-- Weights for extrapolating to the origin. -/
noncomputable def atZero (x : α → K) (a : α) : K :=
  ∏ b ∈ univ.erase a, x b / (x b - x a)

theorem basis_eval_zero (x : α → K) (a : α) :
    (Lagrange.basis univ x a).eval 0 = atZero x a := by
  rw [Lagrange.basis, atZero, eval_prod]
  refine prod_congr rfl fun b _ => ?_
  rw [basisDivisor, eval_mul, eval_sub, eval_X, eval_C, eval_C, zero_sub, inv_mul_eq_div,
    ← neg_div_neg_eq (x b) (x b - x a), neg_sub]

theorem eval_zero_interpolate (x y : α → K) :
    (interpolate univ x y).eval 0 = ∑ a, atZero x a * y a := by
  rw [interpolate_apply, eval_finsetSum]
  exact sum_congr rfl fun a _ => by rw [eval_mul, basis_eval_zero, eval_C, mul_comm]

theorem eval_zero_eq_sum {x : α → K} (hx : Function.Injective x)
    {p : Polynomial K} (hp : p.natDegree < Fintype.card α) :
    p.eval 0 = ∑ a, atZero x a * p.eval (x a) := by
  have hd : p.degree < (univ : Finset α).card := by
    rw [card_univ]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp)
  calc
    _ = (interpolate univ x fun a => p.eval (x a)).eval 0 :=
      congrArg (eval 0) (eq_interpolate hx.injOn hd)
    _ = _ := eval_zero_interpolate _ _

theorem sum_atZero [Nonempty α] {x : α → K} (hx : Function.Injective x) :
    ∑ a, atZero x a = 1 := by
  simpa using (eval_zero_eq_sum hx (p := 1) (by simp [Fintype.card_pos])).symm

theorem complex_atZero (x : α → ℝ) (a : α) :
    ((atZero x a : ℝ) : ℂ) = atZero (fun i => (x i : ℂ)) a := by
  simp [atZero]

/-- Positive mass of the signed extrapolation functional. -/
noncomputable def endpointMass (x : α → ℝ) : ℝ := ∑ a, max (atZero x a) 0

theorem endpointMass_eq [Nonempty α] {x : α → ℝ} (hx : Function.Injective x) :
    endpointMass x = 1 + ∑ a, max (-atZero x a) 0 := by
  rw [endpointMass, ← sum_atZero hx, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rcases le_total 0 (atZero x a) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), add_neg_cancel]

theorem one_le_endpointMass [Nonempty α] {x : α → ℝ} (hx : Function.Injective x) :
    1 ≤ endpointMass x := by
  rw [endpointMass_eq hx]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => le_max_right _ _)

theorem eval_zero_le_endpointMass {x : α → ℝ} (hx : Function.Injective x)
    {p : Polynomial ℝ} (hp : p.natDegree < Fintype.card α)
    (hb : ∀ a, p.eval (x a) ∈ Set.Icc (0 : ℝ) 1) :
    p.eval 0 ≤ endpointMass x := by
  rw [eval_zero_eq_sum hx hp, endpointMass]
  refine sum_le_sum fun a _ => ?_
  rcases le_total 0 (atZero x a) with h | h
  · exact (mul_le_of_le_one_right h (hb a).2).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg h (hb a).1).trans (le_max_right _ _)

/-- A polynomial attaining the endpoint maximum, with all nodal
values in `{0,1}`. -/
theorem exists_eval_zero_eq_endpointMass [Nonempty α] {x : α → ℝ}
    (hx : Function.Injective x) :
    ∃ p : Polynomial ℝ, p.natDegree < Fintype.card α ∧ p.eval 0 = endpointMass x ∧
      ∀ a, p.eval (x a) = 0 ∨ p.eval (x a) = 1 := by
  let y (a : α) : ℝ := if 0 < atZero x a then 1 else 0
  refine ⟨interpolate univ x y, ?_, ?_, fun a => ?_⟩
  · rw [← card_univ]
    exact (natDegree_le_of_degree_le (degree_interpolate_le _ hx.injOn)).trans_lt
      (Nat.sub_lt (card_pos.mpr univ_nonempty) zero_lt_one)
  · rw [eval_zero_interpolate, endpointMass]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : 0 < atZero x a
    · simp [y, h, max_eq_left h.le]
    · simp [y, h, max_eq_right (not_lt.mp h)]
  · rw [eval_interpolate_at_node y hx.injOn (mem_univ a)]
    unfold y
    split <;> simp

end Lagrange
