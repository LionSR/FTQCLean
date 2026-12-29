/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.FinrankMap

/-!
# Nullity of a subfamily of vectors

The number of independent relations among a subfamily is a monotone supermodular
set function. Counting only relations within classes of a partition gives a lower bound.
-/

open Finset Module Submodule

variable (K : Type*) {V W α β : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  (g : α → V)

/-- Dimension of the space of relations among the rows indexed by `A`. -/
noncomputable def rowNullity (A : Finset α) : ℕ :=
  A.card - finrank K (span K (g '' (A : Set α)))

namespace rowNullity

theorem rank_le_card (A : Finset α) :
    finrank K (span K (g '' (A : Set α))) ≤ A.card := by
  have h : Set.range (fun i : A => g i) = g '' (A : Set α) := Set.range_comp _ _ |>.trans
    (by rw [Subtype.range_coe])
  rw [← h, ← Fintype.card_coe]
  exact finrank_range_le_card _

@[simp] theorem empty : rowNullity K g ∅ = 0 := by simp [rowNullity]

theorem congr {g' : α → V} {A : Finset α} (h : ∀ i ∈ A, g i = g' i) :
    rowNullity K g A = rowNullity K g' A := by
  rw [rowNullity, rowNullity, Set.EqOn.image_eq (show Set.EqOn g g' A from fun i hi => h i hi)]

variable [FiniteDimensional K V]

theorem supermodular [DecidableEq α] (A B : Finset α) :
    rowNullity K g A + rowNullity K g B ≤
      rowNullity K g (A ∪ B) + rowNullity K g (A ∩ B) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (span K (g '' (A : Set α)))
    (span K (g '' (B : Set α)))
  have hs : span K (g '' ((A ∩ B : Finset α) : Set α)) ≤
      span K (g '' (A : Set α)) ⊓ span K (g '' (B : Set α)) := by
    rw [coe_inter]
    exact le_inf (span_mono (Set.image_mono Set.inter_subset_left))
      (span_mono (Set.image_mono Set.inter_subset_right))
  rw [← Submodule.span_union, ← Set.image_union, ← coe_union] at h
  have hi := Submodule.finrank_mono hs
  have ha := rank_le_card K g A
  have hb := rank_le_card K g B
  have hc := card_union_add_card_inter A B
  unfold rowNullity
  omega

theorem mono : Monotone (rowNullity K g) := by
  classical
  intro A B h
  have hs := supermodular K g A (B \ A)
  rw [union_sdiff_of_subset h, inter_sdiff_self, empty, add_zero] at hs
  exact (Nat.le_add_right _ _).trans hs

/-- A relation supported on a single class is also a relation on the whole family.
Relations from distinct classes are independent of one another. -/
theorem sum_fibers_le [Fintype α] [Fintype β] [DecidableEq β] (c : α → β) :
    ∑ j, rowNullity K g (univ.filter fun i => c i = j) ≤ rowNullity K g univ := by
  classical
  suffices ∀ T : Finset β, ∑ j ∈ T, rowNullity K g (univ.filter fun i => c i = j) ≤
      rowNullity K g (univ.filter fun i => c i ∈ T) by simpa using this univ
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
    let A := univ.filter fun i => c i = j
    let B := univ.filter fun i => c i ∈ T
    have h₁ : A ∪ B = univ.filter fun i => c i ∈ insert j T := by ext; simp [A, B]
    have h₂ : A ∩ B = ∅ := by
      ext i
      by_cases hi : c i = j <;> simp [A, B, hi, hj]
    have h := supermodular K g A B
    rw [h₁, h₂, empty, add_zero] at h
    rw [sum_insert hj]
    exact (Nat.add_le_add_left ih _).trans h

/-- For an independent family, all relations after projection come from vectors
in the kernel of the projection. -/
theorem comp_eq [Fintype α] [AddCommGroup W] [Module K W] (P : V →ₗ[K] W)
    (h : LinearIndependent K g) :
    rowNullity K (P ∘ g) univ =
      finrank K (span K (Set.range g) ⊓ LinearMap.ker P : Submodule K V) := by
  have hdim := Submodule.finrank_map_add_finrank_inf_ker P (span K (Set.range g))
  rw [map_span, ← Set.range_comp, finrank_span_eq_card h] at hdim
  rw [rowNullity, card_univ, coe_univ, Set.image_univ]
  omega

end rowNullity
