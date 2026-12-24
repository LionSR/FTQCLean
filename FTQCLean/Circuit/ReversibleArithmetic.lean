/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Basic.Complex.Basic

/-!
# Reversible controlled arithmetic on a finite basis

The control register is left intact. The computation can change a scalar
target or an entire indexed target. Composition and the matrix convention
are explicit so a reversible classical map can be used coherently.
-/

namespace FTQCLean.ReversibleArithmetic

variable {C A B : Type}

/-- Add an offset to the target, depending on two independent input
values in the unchanged control register if desired. -/
def controlledAdd [AddGroup A] (offset : C → A) : C × A ≃ C × A where
  toFun x := (x.1, x.2 + offset x.1)
  invFun x := (x.1, x.2 - offset x.1)
  left_inv _x := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _x := Prod.ext rfl (sub_add_cancel _ _)

@[simp] theorem controlledAdd_apply [AddGroup A] (offset : C → A) (x : C × A) :
    controlledAdd offset x = (x.1, x.2 + offset x.1) := rfl

@[simp] theorem controlledAdd_symm_apply [AddGroup A] (offset : C → A) (x : C × A) :
    (controlledAdd offset).symm x = (x.1, x.2 - offset x.1) := rfl

/-- Two additions with the same retained controls combine coherently.
The order in the target sum is the order in which the gates run. -/
theorem controlledAdd_trans [AddGroup A] (f g : C → A) :
    (controlledAdd f).trans (controlledAdd g) = controlledAdd (fun c => f c + g c) := by
  apply Equiv.ext
  intro x
  exact Prod.ext rfl (add_assoc _ _ _)

/-- Reverse one arithmetic gate without computing a separate inverse
of its unchanged control expression. -/
theorem controlledAdd_symm [AddGroup A] (f : C → A) :
    (controlledAdd f).symm = controlledAdd (fun c => -f c) := by
  apply Equiv.ext
  intro x
  exact Prod.ext rfl (sub_eq_add_neg _ _)

/-- Lift an arithmetic gate to a state with an untouched spectator
register. This construction keeps entangled spectators in the basis. -/
def controlledAddWithRest [AddGroup A] (offset : C → A) : C × A × B ≃ C × A × B :=
  (Equiv.prodAssoc C A B).symm.trans
    ((Equiv.prodCongr (controlledAdd offset) (Equiv.refl B)).trans (Equiv.prodAssoc C A B))

@[simp] theorem controlledAddWithRest_apply [AddGroup A] (offset : C → A)
    (x : C × A × B) :
    controlledAddWithRest offset x = (x.1, x.2.1 + offset x.1, x.2.2) := rfl

@[simp] theorem controlledAddWithRest_symm_apply [AddGroup A] (offset : C → A)
    (x : C × A × B) :
    (controlledAddWithRest offset).symm x = (x.1, x.2.1 - offset x.1, x.2.2) := rfl

/-- Matrix for the forward map on basis kets. Mathlib's `permMatrix`
acts by pullback, so the inverse is used at the matrix boundary. -/
def forwardMatrix [DecidableEq B] (e : B ≃ B) : Matrix B B ℂ :=
  Equiv.Perm.permMatrix ℂ e.symm

theorem forwardMatrix_mulVec [DecidableEq B] [Fintype B] (e : B ≃ B) (x : B → ℂ) :
    (forwardMatrix e).mulVec x = fun b => x (e.symm b) := by
  exact Matrix.permMatrix_mulVec _

theorem forward_entry {Z : Type} [DecidableEq Z] (e : Equiv.Perm Z) (x y : Z) :
    forwardMatrix e x y = if e.symm x = y then 1 else 0 := by
  simp only [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]

open Matrix in
theorem forward_gram {Z : Type} [DecidableEq Z] [Fintype Z] (e : Equiv.Perm Z) :
    (forwardMatrix e)ᴴ * forwardMatrix e = 1 := by
  simp only [forwardMatrix, conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
    mul_inv_cancel, Matrix.permMatrix_one]

/-- Unchanged target coordinates need not be charged as modified by
the gate. This form is useful when comparing support footprints. -/
theorem controlledAdd_coord_eq {ι : Type} [AddGroup A]
    (f : C → ι → A) (x : C × (ι → A)) (i : ι) (h : f x.1 i = 0) :
    (controlledAdd f x).2 i = x.2 i := by
  change x.2 i + f x.1 i = x.2 i
  rw [h, add_zero]

end FTQCLean.ReversibleArithmetic
