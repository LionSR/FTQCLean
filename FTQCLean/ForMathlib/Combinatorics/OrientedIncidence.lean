/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.IncMatrix
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Oriented incidence matrices and the graph Laplacian

`Mathlib.Combinatorics.SimpleGraph.IncMatrix` lists as TODO the oriented incidence matrix and the
definition of the graph Laplacian through it. An orientation of `G` is a choice `t e ∈ e` of a
tail for every edge `e`. The oriented incidence matrix `B` has entry `1` at `(t e, e)`, `-1` at
the other endpoint of `e`, and `0` elsewhere. We show that for **every** orientation,
`B Bᵀ = G.lapMatrix R`, and that every column of `B` sums to zero.

## Main results

* `OrientedInc.orientedIncMatrix`: the oriented incidence matrix.
* `OrientedInc.mul_apply_mul`: `B u e B w e = ±(inc u e · inc w e)`, with sign `-` iff `u ≠ w`.
* `OrientedInc.mul_transpose_eq_lapMatrix`: `B Bᵀ = L`, independently of the orientation.
* `OrientedInc.sum_orientedIncMatrix_apply`: the columns of `B` sum to zero.
-/

open Finset Matrix SimpleGraph

namespace OrientedInc

variable {V R : Type*} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]

/-- The oriented incidence matrix for the orientation `t` (the tail of each edge). -/
def orientedIncMatrix (R : Type*) [Ring R] (t : Sym2 V → V) : Matrix V (Sym2 V) R :=
  of fun v e => if v = t e then G.incMatrix R v e else -G.incMatrix R v e

variable {G} [Ring R] {t : Sym2 V → V}

theorem orientedIncMatrix_apply (v : V) (e : Sym2 V) :
    orientedIncMatrix G R t v e = if v = t e then G.incMatrix R v e else -G.incMatrix R v e :=
  rfl

/-- Products of entries of the oriented incidence matrix. -/
theorem mul_apply_mul (ht : ∀ e ∈ G.edgeSet, t e ∈ e) (u w : V) (e : Sym2 V) :
    orientedIncMatrix G R t u e * orientedIncMatrix G R t w e =
      if u = w then G.incMatrix R u e * G.incMatrix R w e
      else -(G.incMatrix R u e * G.incMatrix R w e) := by
  simp only [orientedIncMatrix_apply]
  by_cases huw : u = w
  · subst huw
    rw [ite_eq_left_iff.2 (fun h => absurd rfl h)]
    split_ifs <;> simp
  rw [ite_eq_right huw]
  by_cases hmem : e ∈ G.incidenceSet u ∧ e ∈ G.incidenceSet w
  · obtain ⟨⟨heu, hu⟩, ⟨-, hw⟩⟩ := hmem
    have he : e = s(u, w) := (Sym2.mem_and_mem_iff huw).1 ⟨hu, hw⟩
    have htm := ht e heu
    rw [he, Sym2.mem_iff] at htm
    rw [he] at *
    rcases htm with h | h
    · rw [ite_eq_left_iff.2 (fun hne => absurd h.symm hne), ite_eq_right_iff.2 ?_]
      · simp
      · intro hw'
        exact absurd (hw'.trans h) (Ne.symm huw)
    · rw [ite_eq_right_iff.2 ?_, ite_eq_left_iff.2 (fun hne => absurd h.symm hne)]
      · simp
      · intro hu'
        exact absurd (hu'.trans h) huw
  · have h0 : G.incMatrix R u e * G.incMatrix R w e = 0 := by
      rw [incMatrix_apply_mul_incMatrix_apply, Set.indicator_of_notMem hmem]
    split_ifs <;> simp [h0]

variable [Fintype V]

/-- **The Laplacian is `B Bᵀ`** for the oriented incidence matrix `B` of any orientation. -/
theorem mul_transpose_eq_lapMatrix (ht : ∀ e ∈ G.edgeSet, t e ∈ e) :
    orientedIncMatrix G R t * (orientedIncMatrix G R t)ᵀ = G.lapMatrix R := by
  ext u w
  rw [Matrix.mul_apply]
  simp only [transpose_apply, mul_apply_mul ht]
  have hinc := congrFun (congrFun (G.incMatrix_mul_transpose (R := R)) u) w
  rw [Matrix.mul_apply] at hinc
  simp only [transpose_apply, of_apply] at hinc
  rw [lapMatrix, Matrix.sub_apply, degMatrix, adjMatrix_apply, diagonal_apply]
  by_cases huw : u = w
  · subst huw
    simp only [ite_true] at hinc ⊢
    rw [hinc, ite_eq_right_iff.2 fun h' => absurd h' (G.irrefl), sub_zero]
  · simp only [huw, ite_false] at hinc ⊢
    rw [sum_neg_distrib, hinc]
    split_ifs <;> simp

/-- The columns of an oriented incidence matrix sum to zero. -/
theorem sum_orientedIncMatrix_apply (ht : ∀ e ∈ G.edgeSet, t e ∈ e) (e : Sym2 V) :
    ∑ v, orientedIncMatrix G R t v e = 0 := by
  by_cases he : e ∈ G.edgeSet
  · induction e using Sym2.ind with
    | _ a b =>
    have hab : a ≠ b := G.ne_of_adj he
    have hsupp : ∀ v ∈ (univ : Finset V), v ∉ ({a, b} : Finset V) →
        orientedIncMatrix G R t v s(a, b) = 0 := by
      intro v _ hv
      simp only [mem_insert, mem_singleton, not_or] at hv
      have hnot : s(a, b) ∉ G.incidenceSet v := fun hmem =>
        (Sym2.mem_iff.1 hmem.2).elim hv.1 hv.2
      rw [orientedIncMatrix_apply, incMatrix_of_notMem_incidenceSet (G := G) (R := R) (h := hnot)]
      simp
    rw [← sum_subset (subset_univ {a, b}) hsupp, sum_pair hab]
    have ha : s(a, b) ∈ G.incidenceSet a := ⟨he, Sym2.mem_mk_left _ _⟩
    have hb : s(a, b) ∈ G.incidenceSet b := ⟨he, Sym2.mem_mk_right _ _⟩
    simp only [orientedIncMatrix_apply,
      incMatrix_of_mem_incidenceSet (G := G) (R := R) (h := ha),
      incMatrix_of_mem_incidenceSet (G := G) (R := R) (h := hb)]
    have htm := ht _ he
    rw [Sym2.mem_iff] at htm
    rcases htm with h | h <;> rw [h] <;> simp [hab, hab.symm]
  · apply sum_eq_zero
    intro v _
    rw [orientedIncMatrix_apply, incMatrix_of_notMem_incidenceSet]
    · simp
    · exact fun h => he h.1

end OrientedInc
