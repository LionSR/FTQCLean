/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialInterpolation

/-!
# Polynomial completion and the dual-distance step

Prescribing a logical evaluation at zero and arbitrary values on a
subset of nonzero nodes consumes at most the size of that subset in
degree. Consequently no nonzero vector supported on at most `d`
locations is orthogonal to all degree-`d` zero-label words.

This is the interpolation content in the polynomial-code distance
theorem, distinct from a fault-tolerant circuit for recovery.
-/

open Finset Polynomial
open scoped BigOperators Polynomial

namespace FTQCLean.AharonovBenOr

variable {K I : Type} [Field K] [DecidableEq I]

/-- Fill a specified logical label and a subset of physical coordinates. -/
noncomputable def fillZeroAnd (nodes : I → K) (s : Finset I) (label : K)
    (value : I → K) : K[X] :=
  C label + X * Lagrange.interpolate s nodes (fun i => (value i - label) / nodes i)

@[simp] theorem eval_zero_fillZeroAnd (nodes : I → K) (s : Finset I) (label : K)
    (value : I → K) : (fillZeroAnd nodes s label value).eval 0 = label := by
  simp [fillZeroAnd]

theorem eval_fillZeroAnd_at_node (nodes : I → K) {s : Finset I}
    (hnodes : Set.InjOn nodes s) {i : I} (hi : i ∈ s) (h0 : nodes i ≠ 0)
    (label : K) (value : I → K) :
    (fillZeroAnd nodes s label value).eval (nodes i) = value i := by
  rw [fillZeroAnd, eval_add, eval_C, eval_mul, eval_X,
    Lagrange.eval_interpolate_at_node _ hnodes hi]
  rw [mul_comm (nodes i), div_mul_cancel₀ _ h0]
  simp

theorem natDegree_fillZeroAnd_le (nodes : I → K) (s : Finset I)
    (hnodes : Set.InjOn nodes s) (label : K) (value : I → K) :
    (fillZeroAnd nodes s label value).natDegree ≤ s.card := by
  unfold fillZeroAnd
  refine natDegree_add_le_of_degree_le (by simp) ?_
  let g := Lagrange.interpolate s nodes (fun i => (value i - label) / nodes i)
  by_cases hg : g = 0
  · change (X * g).natDegree ≤ s.card
    simp [hg]
  · have hlt : g.natDegree < s.card :=
      (natDegree_lt_iff_degree_lt hg).mpr (Lagrange.degree_interpolate_lt _ hnodes)
    change (X * g).natDegree ≤ s.card
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X]
    omega

omit [DecidableEq I] in
/-- A word completion can choose raw values arbitrarily on up to
`d` specified nonzero nodes while holding the logical label fixed. -/
theorem exists_polynomial_completion (nodes : I → K) (s : Finset I)
    (hnodes : Set.InjOn nodes s) (h0 : ∀ i ∈ s, nodes i ≠ 0) {d : Nat}
    (hcard : s.card ≤ d) (label : K) (value : I → K) :
    ∃ f : K[X], f.natDegree ≤ d ∧ f.eval 0 = label ∧
      ∀ i ∈ s, f.eval (nodes i) = value i := by
  classical
  exact ⟨fillZeroAnd nodes s label value, (natDegree_fillZeroAnd_le nodes s hnodes _ _).trans hcard,
    eval_zero_fillZeroAnd _ _ _ _, fun i hi => eval_fillZeroAnd_at_node _ hnodes hi (h0 i hi) _ _⟩

omit [DecidableEq I] in
/-- The dual of the zero-label evaluation code has no nonzero word of
weight at most the degree. This version does not require the index type
to be finite: the claimed word is supported on the supplied finset. -/
theorem eq_zero_of_supported_orthogonal (nodes : I → K) (s : Finset I)
    (hnodes : Set.InjOn nodes s) (h0 : ∀ i ∈ s, nodes i ≠ 0) {d : Nat}
    (hcard : s.card ≤ d) (z : I → K) (hz : ∀ i, i ∉ s → z i = 0)
    (hortho : ∀ f : K[X], f.natDegree ≤ d → f.eval 0 = 0 →
      ∑ i ∈ s, z i * f.eval (nodes i) = 0) : z = 0 := by
  classical
  funext j
  by_cases hj : j ∈ s
  · obtain ⟨f, hf, hf0, hfvals⟩ :=
      exists_polynomial_completion nodes s hnodes h0 hcard 0 (fun i => if i = j then 1 else 0)
    have h := hortho f hf hf0
    rw [show (∑ i ∈ s, z i * f.eval (nodes i)) = ∑ i ∈ s, if i = j then z i else 0 by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [hfvals i hi, mul_ite, mul_one, mul_zero]] at h
    simpa [sum_ite_eq', hj] using h
  · exact hz j hj

/-- The locator polynomial for a prescribed set of roots. -/
noncomputable def locator (nodes : I → K) (s : Finset I) : K[X] :=
  ∏ i ∈ s, (X - C (nodes i))

omit [DecidableEq I] in
theorem natDegree_locator (nodes : I → K) (s : Finset I) :
    (locator nodes s).natDegree = s.card := by
  rw [locator, natDegree_prod]
  · simp
  · intro j _
    exact X_sub_C_ne_zero _

omit [DecidableEq I] in
theorem eval_locator_eq_zero_iff (nodes : I → K) (s : Finset I) (y : K) :
    (locator nodes s).eval y = 0 ↔ ∃ i ∈ s, y = nodes i := by
  simp [locator, eval_prod, prod_eq_zero_iff, sub_eq_zero]

omit [DecidableEq I] in
/-- Every unknown coordinate outside the prescribed distinct root set
is nonzero, and the secret is nonzero if the roots exclude zero. -/
theorem locator_exact_zero_word (nodes : I → K) (hinj : Function.Injective nodes)
    (s : Finset I) (h0 : ∀ i ∈ s, nodes i ≠ 0) :
    (locator nodes s).eval 0 ≠ 0 ∧
      ∀ i, (locator nodes s).eval (nodes i) = 0 ↔ i ∈ s := by
  constructor
  · rw [ne_eq, eval_locator_eq_zero_iff]
    rintro ⟨i, hi, hh⟩
    exact h0 i hi hh.symm
  · intro i
    rw [eval_locator_eq_zero_iff]
    exact ⟨fun ⟨j, hj, he⟩ => hinj he ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

/-- The interpolation weight at zero on exactly the selected nodes. -/
noncomputable def subsetZeroWeight (nodes : I → K) (s : Finset I) (i : I) : K :=
  if i ∈ s then (Lagrange.basis s nodes i).eval 0 else 0

theorem subsetZeroWeight_nonzero (nodes : I → K) (s : Finset I)
    (hnodes : Set.InjOn nodes s) (h0 : ∀ i ∈ s, nodes i ≠ 0) {i : I} (hi : i ∈ s) :
    subsetZeroWeight nodes s i ≠ 0 := by
  rw [subsetZeroWeight, ite_eq_left hi, Lagrange.basis, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  obtain ⟨hji, hj⟩ := Finset.mem_erase.mp hj
  have hne : nodes i ≠ nodes j := fun h => hji (hnodes hi hj h).symm
  simp [Lagrange.basisDivisor, h0 j hj, sub_ne_zero.mpr hne]

theorem sum_subsetZeroWeight (nodes : I → K) (s : Finset I)
    (hnodes : Set.InjOn nodes s) (f : K[X]) (hf : f.degree < s.card) :
    (∑ i ∈ s, subsetZeroWeight nodes s i * f.eval (nodes i)) = f.eval 0 := by
  rw [show (∑ i ∈ s, subsetZeroWeight nodes s i * f.eval (nodes i)) =
    ∑ i ∈ s, (Lagrange.basis s nodes i).eval 0 * f.eval (nodes i) by
      exact Finset.sum_congr rfl (fun i hi => by rw [subsetZeroWeight, ite_eq_left hi])]
  have h := Lagrange.eq_interpolate hnodes hf
  nth_rw 2 [h]
  simp [Lagrange.interpolate, eval_finsetSum, mul_comm]

end FTQCLean.AharonovBenOr
