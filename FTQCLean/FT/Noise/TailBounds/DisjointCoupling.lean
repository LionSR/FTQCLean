/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.ShearerMeasure
import FTQCLean.FT.Noise.Models.ForcedFaults

/-!
# Coupling independent faults across a conflict graph

Take two copies of a list of triggers. A conflict between i and j
prohibits i firing in the first copy and j firing in the second. Each
copy separately has the original product law. Conditioning a set of
triggers in one copy to fire fixes their neighbors in the other copy
to be absent and preserves the other independent rates.
-/

open Finset ShearerMeasure

namespace FaultCoupling

variable {α : Type*} [DecidableEq α] (N : α → Finset α) (p : α → ℝ)

/-- The bipartite graph with the prescribed cross-copy conflicts. -/
def cross : α ⊕ α → Finset (α ⊕ α)
  | .inl i => (N i).map Function.Embedding.inr
  | .inr i => (N i).map Function.Embedding.inl

omit [DecidableEq α] in
private theorem cross_symm (hs : ∀ i j, i ∈ N j ↔ j ∈ N i) (i j : α ⊕ α) :
    i ∈ cross N j ↔ j ∈ cross N i := by
  cases i <;> cases j <;> simp [cross, hs]

private theorem cross_criterion {x : α → ℝ} (h : Criterion N p x) :
    Criterion (cross N) (Sum.elim p p) (Sum.elim x x) where
  nonneg i := by cases i <;> exact h.nonneg _
  lower i := by cases i <;> exact h.lower _
  upper i := by cases i <;> exact h.upper _
  root i := by cases i <;> simp [cross, prod_map, h.root]
  boundary i j := by
    have hl (i j : α) : ((N i).map Function.Embedding.inl : Finset (α ⊕ α)).erase (.inl j) =
        ((N i).erase j).map Function.Embedding.inl := (map_erase _ _ _).symm
    have hr (i j : α) : ((N i).map Function.Embedding.inr : Finset (α ⊕ α)).erase (.inr j) =
        ((N i).erase j).map Function.Embedding.inr := (map_erase _ _ _).symm
    rcases i with i | i <;> rcases j with j | j <;> intro hj
    · simp [cross] at hj
    · simpa [cross, hr, prod_map, -map_erase] using
        h.boundary i j (by simpa [cross] using hj)
    · simpa [cross, hl, prod_map, -map_erase] using
        h.boundary i j (by simpa [cross] using hj)
    simp [cross] at hj

variable [Fintype α]

private theorem cross_moments (hs : ∀ i j, i ∈ N j ↔ j ∈ N i) (S T : Finset α) :
    moments (cross N) (Sum.elim p p) (S.disjSum T) =
      if Disjoint (S.biUnion N) T then (∏ i ∈ S, p i) * ∏ j ∈ T, p j else 0 := by
  have h : (∀ i ∈ S.disjSum T, Disjoint (S.disjSum T) (cross N i)) ↔
      Disjoint (S.biUnion N) T := by
    constructor
    · intro hv
      apply disjoint_left.2
      intro j hj ht
      obtain ⟨i, hi, hij⟩ := mem_biUnion.1 hj
      exact disjoint_left.1 (hv (.inl i) (by simpa using hi))
        (inr_mem_disjSum.2 ht) (by simpa [cross] using hij)
    intro hd i hi
    apply disjoint_left.2
    intro j hj hij
    rcases i with i | i <;> rcases j with j | j
    · simp [cross] at hij
    · exact disjoint_left.1 hd
        (mem_biUnion.2 ⟨i, inl_mem_disjSum.1 hi, by simpa [cross] using hij⟩)
        (inr_mem_disjSum.1 hj)
    · exact disjoint_left.1 hd
        (mem_biUnion.2 ⟨j, inl_mem_disjSum.1 hj, (hs j i).1 (by simpa [cross] using hij)⟩)
        (inr_mem_disjSum.1 hi)
    simp [cross] at hij
  simp only [moments, h, prod_disjSum, Sum.elim_inl, Sum.elim_inr]

/-- A coupling specified by the law of the second copy when an
arbitrary list of first-copy triggers is prescribed. -/
structure Law where
  mass : Finset α → Finset α → ℝ
  nonneg : ∀ A C, 0 ≤ mass A C
  joint : ∀ S C, (∑ A : Finset α with S ⊆ A, mass A C) =
    (∏ i ∈ S, p i) * faultWeight (force p ∅ (S.biUnion N)) C

/-- Shearer's measure on the two copies implements the coupling. -/
theorem exists_law (hs : ∀ i j, i ∈ N j ↔ j ∈ N i) {x : α → ℝ} (hc : Criterion N p x) :
    Nonempty (Law N p) := by
  obtain ⟨w, hw, hm⟩ := ShearerMeasure.exists_law (cross N) (Sum.elim p p)
    (cross_symm N hs) (by intro i; cases i <;> simp [cross]) (cross_criterion N p hc)
  refine ⟨⟨fun A C => w (A.disjSum C), fun A C => hw _, ?_⟩⟩
  intro S C
  suffices (fun C => ∑ A : Finset α with S ⊆ A, w (A.disjSum C)) =
      fun C => (∏ i ∈ S, p i) * faultWeight (force p ∅ (S.biUnion N)) C from congrFun this C
  apply tail_injective
  funext T
  rw [tail, tail, ← mul_sum, sum_faultWeight_superset]
  have he : (∑ C : Finset α with T ⊆ C, ∑ A : Finset α with S ⊆ A, w (A.disjSum C)) =
      tail w (S.disjSum T) := by
    rw [sum_comm, tail]
    conv_rhs => rw [sum_filter, ← Finset.sumEquiv.symm.toEquiv.sum_comp,
      Fintype.sum_prod_type]
    simp only [sum_filter, OrderIso.coe_toEquiv, sumEquiv_symm_apply, disjSum_subset,
      toLeft_disjSum, toRight_disjSum, ite_and, sum_ite_irrel, sum_const_zero]
  rw [he, hm, cross_moments N p hs]
  split
  · rename_i h
    exact congrArg (_ * ·) (prod_congr rfl fun j hj =>
      (by simp [force, disjoint_right.1 h hj]))
  rename_i h
  obtain ⟨j, hj, ht⟩ := not_disjoint_iff.1 h
  rw [prod_eq_zero ht (by simp [force, hj]), mul_zero]

namespace Law

variable {N p} (W : Law N p)

theorem left (A : Finset α) : ∑ C, W.mass A C = faultWeight p A := by
  suffices (fun A => ∑ C, W.mass A C) = faultWeight p from congrFun this A
  apply tail_injective
  funext S
  rw [tail, tail, sum_comm, sum_faultWeight_superset]
  simp_rw [W.joint, ← mul_sum, sum_faultWeight, mul_one]

theorem right (C : Finset α) : ∑ A, W.mass A C = faultWeight p C := by
  have he : force p ∅ ∅ = p := by ext; simp [force]
  simpa [he] using W.joint ∅ C

/-- Uniform control of the conditional moments, stated without division.
Only triggers in the conflicting neighborhoods cost a survival factor. -/
theorem joint_le (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (S C : Finset α) {v : ℝ} (hv : 0 ≤ v)
    (h : (∏ i ∈ S, p i) ≤ v * ∏ j ∈ S.biUnion N, (1 - p j)) :
    (∑ A with S ⊆ A, W.mass A C) ≤ v * faultWeight p C := by
  have h₀ (i) : 0 ≤ force p ∅ (S.biUnion N) i := by
    simp only [force, notMem_empty, ite_false]
    split <;> simp [hp]
  have h₁ (i) : force p ∅ (S.biUnion N) i ≤ 1 := by
    simp only [force, notMem_empty, ite_false]
    split <;> simp [hp']
  have he := faultWeight_forced p (show Disjoint (∅ : Finset α) (S.biUnion N) by simp) C
  rw [prod_empty, one_mul] at he
  rw [W.joint]
  refine (mul_le_mul_of_nonneg_right h (faultWeight_nonneg h₀ h₁ C)).trans ?_
  rw [mul_assoc, ← he]
  exact mul_le_mul_of_nonneg_left (by split <;> simp [faultWeight_nonneg hp hp']) hv

/-- A positive-mass pair contains no conflicting triggers. -/
theorem disjoint {A C : Finset α} (h : W.mass A C ≠ 0) : Disjoint (A.biUnion N) C := by
  by_contra hn
  obtain ⟨i, hi, hc⟩ := not_disjoint_iff.1 hn
  have hwt : faultWeight (force p ∅ (A.biUnion N)) C = 0 := by
    rw [faultWeight, prod_eq_zero hc (by simp [force, hi]), zero_mul]
  have ht := W.joint A C
  rw [hwt, mul_zero] at ht
  exact h (le_antisymm ((single_le_sum (f := fun T => W.mass T C)
    (fun T _ => W.nonneg T C) (show A ∈ univ.filter (A ⊆ ·) by simp)).trans_eq ht)
    (W.nonneg _ _))

end Law

end FaultCoupling
