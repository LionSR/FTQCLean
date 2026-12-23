/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.CoefficientReflection

/-!
# Matching isometries over conjugation-closed coefficient fields
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime.Column

noncomputable section

open scoped ComplexOrder

variable {N J : Type} [Fintype N] [DecidableEq N] [DecidableEq J]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {x y z : N → ℂ}

variable {A D : Matrix N J ℂ}

omit [DecidableEq N] in
theorem columns (h : Aᴴ * A = 1) (i j : J) :
    star (A.col i) ⬝ᵥ A.col j = if i = j then 1 else 0 := by
  change (Aᴴ * A) i j = _
  rw [h, Matrix.one_apply]

theorem rotated (h : Aᴴ * A = 1) (U : Un) :
    (U.val * A)ᴴ * (U.val * A) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.valᴴ,
    show U.valᴴ * U.val = 1 from Matrix.mem_unitaryGroup_iff'.mp U.property,
    Matrix.one_mul, h]

theorem extend_field {S : Subfield ℂ} (hs : ∀ z ∈ S, star z ∈ S)
    (ha : Aᴴ * A = 1) (hd : Dᴴ * D = 1)
    (ea : InField S A) (ed : InField S D)
    (s : Finset J) :
    ∃ U : Un, InField S U.val ∧ ∀ j ∈ s, (U.val * A).col j = D.col j := by
  induction s using Finset.induction with
  | empty => exact ⟨1, InField.one S N, by simp⟩
  | insert i s hi ih =>
    obtain ⟨U, hu, he⟩ := ih
    have ht := rotated ha U
    have hr := hu.mul ea
    obtain ⟨V, hv, hm, hp⟩ := field_alignment hs (x := (U.val * A).col i) (y := D.col i)
      (by simpa using columns ht i i) (by simpa using columns hd i i)
      (fun j => hr j i) (fun j => ed j i)
    refine ⟨V * U, hv.mul hu, fun j hj => ?_⟩
    rw [Submonoid.coe_mul, Matrix.mul_assoc, Matrix.col_mul_eq_mulVec_col]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hm
    have hn : i ≠ j := fun h => hi (h.symm ▸ hj)
    rw [he j hj]
    apply hp
    · rw [← he j hj, columns ht, ite_eq_right hn]
    rw [columns hd, ite_eq_right hn]

theorem extend (ha : Aᴴ * A = 1) (hd : Dᴴ * D = 1) (ea : Algebraic A) (ed : Algebraic D)
    (s : Finset J) :
    ∃ U : Un, Algebraic U.val ∧ ∀ j ∈ s, (U.val * A).col j = D.col j :=
  extend_field algebraicField_star ha hd ea ed s

theorem unitary_field [Finite J] {S : Subfield ℂ} (hs : ∀ z ∈ S, star z ∈ S)
    (ha : Aᴴ * A = 1) (hd : Dᴴ * D = 1)
    (ea : InField S A) (ed : InField S D) :
    ∃ U : Un, InField S U.val ∧ U.val * A = D := by
  let := Fintype.ofFinite J
  obtain ⟨U, hu, he⟩ := extend_field hs ha hd ea ed Finset.univ
  exact ⟨U, hu, Matrix.ext_col (fun j => he j (Finset.mem_univ _))⟩

theorem unitary [Finite J] (ha : Aᴴ * A = 1) (hd : Dᴴ * D = 1)
    (ea : Algebraic A) (ed : Algebraic D) :
    ∃ U : Un, Algebraic U.val ∧ U.val * A = D :=
  unitary_field algebraicField_star ha hd ea ed

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime.Column
