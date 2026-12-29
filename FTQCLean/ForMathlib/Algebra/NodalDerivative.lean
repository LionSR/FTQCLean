/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Translation estimates in the barycentric norm

At interpolation nodes, the differentiation matrix has a convenient
form after conjugation by the diagonal matrix of nodal weights.
In the weighted supremum norm its norm is at most twice the largest
row sum of reciprocal distances. The mean value theorem then controls
nearby evaluations, even when ordinary interpolation is ill-conditioned.
-/

open Finset Polynomial

namespace Lagrange

variable {α K : Type*} [Fintype α] [DecidableEq α] [Field K] {x : α → K}

/-- Cancelling all but one difference in a nodal product. -/
private theorem nodal_cancel (hx : Function.Injective x) {i j : α} (hij : i ≠ j) :
    nodalWeight univ x i * (nodal ((univ.erase i).erase j) x).eval (x i) =
      (x i - x j)⁻¹ := by
  have hi := nodalWeight_ne_zero (s := univ) hx.injOn (mem_univ i)
  have hj : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ _⟩
  rw [nodalWeight_eq_eval_nodal_erase_inv] at hi ⊢
  simp only [ne_eq, inv_eq_zero] at hi
  have hc := inv_mul_cancel₀ hi
  have he := congrArg (eval (x i)) (nodal_eq_mul_nodal_erase (v := x) hj)
  rw [eval_mul, eval_sub, eval_X, eval_C] at he
  rw [← one_div (x i - x j), eq_div_iff (sub_ne_zero.mpr (hx.ne hij))]
  rw [mul_assoc, mul_comm _ (x i - x j), ← he]
  exact hc

private theorem derivative_basis_node (hx : Function.Injective x) (i j : α) :
    nodalWeight univ x i * (derivative (Lagrange.basis univ x j)).eval (x i) =
      if i = j then nodalWeight univ x i *
        ∑ k ∈ univ.erase i, (x i - x k)⁻¹
      else nodalWeight univ x j * (x i - x j)⁻¹ := by
  rw [basis_eq_prod_sub_inv_mul_nodal_div (mem_univ j),
    ← nodal_erase_eq_nodal_div (mem_univ j), derivative_C_mul, eval_mul, eval_C]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, derivative_nodal, eval_finsetSum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [mul_left_comm, nodal_cancel hx (mem_erase.1 hk).1.symm]
  · rw [ite_eq_right h, eval_nodal_derivative_eval_node_eq
      (mem_erase.2 ⟨h, mem_univ _⟩), erase_right_comm, mul_left_comm, nodal_cancel hx h]

/-- The barycentric differentiation formula, scaled by the weight of
the row being evaluated. -/
theorem nodalWeight_mul_derivative (hx : Function.Injective x) {p : K[X]}
    (hp : p.natDegree < Fintype.card α) (i : α) :
    nodalWeight univ x i * (derivative p).eval (x i) =
      ∑ j ∈ univ.erase i,
        (nodalWeight univ x i * p.eval (x i) + nodalWeight univ x j * p.eval (x j)) /
          (x i - x j) := by
  have hd : p.degree < (univ : Finset α).card := by
    rw [card_univ]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp)
  nth_rw 1 [eq_interpolate hx.injOn hd]
  rw [interpolate_apply, derivative_sum, eval_finsetSum, Finset.mul_sum]
  simp_rw [derivative_C_mul, eval_mul, eval_C, mul_left_comm (nodalWeight univ x i)
    (p.eval _), derivative_basis_node hx]
  rw [← add_sum_erase _ _ (mem_univ i), ite_eq_left rfl,
    Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [ite_eq_right (mem_erase.1 hj).1.symm, div_eq_mul_inv]
  ring


/-- Barycentric weights normalized to one at the distinguished node. -/
noncomputable def normalizedWeight (x : α → K) (a i : α) : K :=
  nodalWeight univ x i / nodalWeight univ x a

theorem normalizedWeight_self (hx : Function.Injective x) (a : α) :
    normalizedWeight x a a = 1 :=
  div_self (nodalWeight_ne_zero hx.injOn (mem_univ _))

theorem normalizedWeight_shift (x : α → K) (a i : α) (c : K) :
    normalizedWeight (fun j => x j + c) a i = normalizedWeight x a i := by
  simp [normalizedWeight, nodalWeight]

/-- The signed weights annihilate every polynomial of degree strictly
below the interpolation degree. -/
theorem sum_normalizedWeight_mul_eval (hx : Function.Injective x) (a : α) {p : K[X]}
    (hp : p.natDegree + 1 < Fintype.card α) :
    ∑ i, normalizedWeight x a i * p.eval (x i) = 0 := by
  have hd : p.degree < (univ : Finset α).card := by
    rw [card_univ]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (show p.natDegree < Fintype.card α by omega))
  have he := coeff_eq_sum hx.injOn hd
  rw [coeff_eq_zero_of_natDegree_lt (by rw [card_univ]; omega)] at he
  simp only [normalizedWeight, div_mul_eq_mul_div, ← Finset.sum_div, nodalWeight,
    prod_inv_distrib]
  simp only [div_eq_mul_inv, mul_comm (p.eval _)] at he
  rw [← he, zero_div]

variable {v : α → ℝ} {Q M r : ℝ}

private theorem weighted_derivative_le (hv : Function.Injective v)
    (hQ : ∀ i, ∑ j ∈ univ.erase i, 1 / |v i - v j| ≤ Q) {a : α}
    {p : ℝ[X]} (hp : p.natDegree < Fintype.card α) (hM : 0 ≤ M)
    (hb : ∀ i, |normalizedWeight v a i * p.eval (v i)| ≤ M) (i : α) :
    |normalizedWeight v a i * (derivative p).eval (v i)| ≤ 2 * Q * M := by
  have he : normalizedWeight v a i * (derivative p).eval (v i) =
      ∑ j ∈ univ.erase i,
        (normalizedWeight v a i * p.eval (v i) + normalizedWeight v a j * p.eval (v j)) /
          (v i - v j) := by
    rw [normalizedWeight, div_mul_eq_mul_div, nodalWeight_mul_derivative hv hp i,
      Finset.sum_div]
    exact sum_congr rfl fun j _ => by unfold normalizedWeight; ring
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ univ.erase i, 2 * M * (1 / |v i - v j|) := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_div, ← mul_div_assoc, mul_one]
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
      exact (abs_add_le _ _).trans ((add_le_add (hb i) (hb j)).trans_eq (two_mul M).symm)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_right_comm (2 : ℝ) Q]
      exact mul_le_mul_of_nonneg_left (hQ i) (by positivity)

private theorem diff_le {p : ℝ[X]} {c x y t B : ℝ}
    (hb : ∀ z, |z - t| ≤ r → |c * (derivative p).eval z| ≤ B)
    (hx : |x - t| ≤ r) (hy : |y - t| ≤ r) :
    |c * (p.eval y - p.eval x)| ≤ B * |y - x| := by
  have he : ∀ z, z ∈ Set.Icc (t - r) (t + r) ↔ |z - t| ≤ r := by
    intro z
    rw [Set.mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have h := (convex_Icc (t - r) (t + r)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => ((p.hasDerivAt z).const_mul c).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact hb z ((he z).1 hz))
    ((he x).2 hx) ((he y).2 hy)
  simpa only [Real.norm_eq_abs, mul_sub] using h

private theorem weighted_translate_le {M : ℝ} (hv : Function.Injective v)
    (hQ : ∀ i, ∑ j ∈ univ.erase i, 1 / |v i - v j| ≤ Q) (hq : 0 ≤ Q)
    (hr : 0 ≤ r) (hr' : 4 * Q * r ≤ 1) {a : α}
    {p : ℝ[X]} (hp : p.natDegree < Fintype.card α) (hM : 0 ≤ M)
    (hb : ∀ i, |normalizedWeight v a i * p.eval (v i)| ≤ M)
    (i : α) (z : ℝ) (hz : |z - v i| ≤ r) :
    |normalizedWeight v a i * p.eval z| ≤ 2 * M := by
  by_cases h : p.natDegree = 0
  · have ht := hb i
    rw [eq_C_of_natDegree_eq_zero h, eval_C] at ht ⊢
    linarith
  have hd := weighted_derivative_le hv hQ hp hM hb
  have hh (y : ℝ) (hy : |y - v i| ≤ r) :
      |normalizedWeight v a i * (derivative p).eval y| ≤ 2 * (2 * Q * M) :=
    weighted_translate_le (M := 2 * Q * M) hv hQ hq hr hr' ((natDegree_derivative_lt h).trans hp)
      (by positivity) hd i y hy
  have ht := diff_le hh (show |v i - v i| ≤ r by simpa using hr) hz
  rw [mul_sub] at ht
  have hs := ht.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have hd' := abs_add_le (normalizedWeight v a i * p.eval z - normalizedWeight v a i *
    p.eval (v i)) (normalizedWeight v a i * p.eval (v i))
  rw [sub_add_cancel] at hd'
  linarith [hb i, mul_le_mul_of_nonneg_right hr' hM]
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt h

/-- Oscillation near each node, uniformly in the number of nodes.
Only the upper bound on the reciprocal row sums enters the estimate. -/
theorem weighted_translation_bound (hv : Function.Injective v)
    (hQ : ∀ i, ∑ j ∈ univ.erase i, 1 / |v i - v j| ≤ Q) (hq : 0 ≤ Q)
    (hr : 0 ≤ r) (hr' : 4 * Q * r ≤ 1) {a : α}
    {p : ℝ[X]} (hp : p.natDegree < Fintype.card α) (hM : 0 ≤ M)
    (hb : ∀ i, |normalizedWeight v a i * p.eval (v i)| ≤ M)
    (i : α) {y z : ℝ} (hy : |y - v i| ≤ r) (hz : |z - v i| ≤ r) :
    |normalizedWeight v a i * (p.eval z - p.eval y)| ≤ 4 * Q * M * |z - y| := by
  have hd := weighted_derivative_le hv hQ hp hM hb
  have hh := weighted_translate_le hv hQ hq hr hr'
    ((natDegree_derivative_le p).trans_lt (by omega)) (by positivity) hd i
  rw [show 4 * Q * M = 2 * (2 * Q * M) by ring]
  exact diff_le hh hy hz

end Lagrange
