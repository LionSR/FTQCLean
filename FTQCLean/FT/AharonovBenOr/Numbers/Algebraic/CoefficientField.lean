/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Matrix

/-!
# Matrix operations over a conjugation-closed subfield
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

variable {I J K : Type}

/-- The effective unitary extension only needs field operations and
complex conjugation. -/
def InField (S : Subfield ℂ) (A : Matrix I J ℂ) := ∀ i j, A i j ∈ S

variable {S : Subfield ℂ}

theorem InField.one (S : Subfield ℂ) (I : Type) [DecidableEq I] :
    InField S (1 : Matrix I I ℂ) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact S.one_mem
  exact S.zero_mem

theorem InField.mul [Fintype J] {A : Matrix I J ℂ} {B : Matrix J K ℂ}
    (h : InField S A) (g : InField S B) : InField S (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact S.sum_mem fun k _ => S.mul_mem (h i k) (g k j)

def algebraicField : Subfield ℂ where
  carrier := {z | IsAlgebraic ℤ z}
  zero_mem' := isAlgebraic_zero
  one_mem' := isAlgebraic_one
  add_mem' := fun h g => IsAlgebraic.add h g
  mul_mem' := fun h g => IsAlgebraic.mul h g
  neg_mem' := fun h => IsAlgebraic.neg h
  inv_mem' := fun _ h => IsAlgebraic.inv h

theorem algebraicField_star : ∀ z ∈ algebraicField, star z ∈ algebraicField :=
  fun _ h => conj_algebraic h

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
