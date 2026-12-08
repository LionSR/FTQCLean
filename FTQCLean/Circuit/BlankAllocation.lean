/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# Local columns across blank allocation

A basis embedding may append new blank sites without changing a
resident site. On the blank input column, a local operator only
samples words obtained by updating that one site.
-/

open Matrix

namespace FTQCLean.BlankAllocation

variable {S T A R : Type} [Fintype S] [Fintype T] [Fintype A]
variable [DecidableEq S] [DecidableEq T] [DecidableEq A]

/-- A right-hand placed operator samples the input coordinate
without changing any other site. -/
theorem mul_placeAt_apply (M : Matrix R (S → A) ℂ) (s : S) (K : Matrix A A ℂ)
    (y : R) (x : S → A) :
    (M * ManyBody.placeAt (X := fun _ : S => A) s K) y x =
      ∑ a : A, M y (Function.update x s a) * K a (x s) := by
  let P := ManyBody.placeAt (X := fun _ : S => A) s K
  have ht : Pᵀ = ManyBody.placeAt (X := fun _ : S => A) s Kᵀ := by
    ext u v
    change ManyBody.placeAt (X := fun _ : S => A) s K v u =
      ManyBody.placeAt (X := fun _ : S => A) s Kᵀ u v
    rw [ManyBody.placeAt_apply, ManyBody.placeAt_apply,
      Matrix.transpose_apply]
    exact if_congr ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩ rfl rfl
  change (M * P) y x = _
  rw [← Matrix.transpose_apply (M := M * P), Matrix.transpose_mul, ht]
  change (ManyBody.placeAt s Kᵀ *ᵥ fun z => M y z) x = _
  rw [ManyBody.placeAt_mulVec_apply]
  simp only [Matrix.transpose_apply, mul_comm]

/-- Move a single local operator from a partially allocated blank
input to the same site of the completed allocation. The coordinate
condition describes the only input words on which its column acts.
The rectangular suffix is arbitrary. -/
theorem transport_zero_entry [Zero A] (M : Matrix R (T → A) ℂ)
    (J : (S → A) ↪ (T → A)) (s : S) (t : T) (K : Matrix A A ℂ)
    (h : ∀ a : A, J (Function.update (0 : S → A) s a) = Function.update (0 : T → A) t a) (y : R) :
    (M * Matrix.basisInclusion J * ManyBody.placeAt (X := fun _ : S => A) s K) y (0 : S → A) =
      (M * ManyBody.placeAt (X := fun _ : T => A) t K) y (0 : T → A) := by
  rw [mul_placeAt_apply, mul_placeAt_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_basisInclusion_apply, h]
  rfl

/-- Allocate a register in its blank basis state. -/
noncomputable def zeroColumn (B : Type) [Zero B] [DecidableEq B] : Matrix B Unit ℂ :=
  Matrix.basisInclusion ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Apply a local operator to a blank partial register, then
allocate the remaining sites and run the supplied suffix. -/
noncomputable def waitColumn [Zero A] (M : Matrix R (T → A) ℂ)
    (J : (S → A) ↪ (T → A)) (s : S) (K : Matrix A A ℂ) : Matrix R Unit ℂ :=
  M * Matrix.basisInclusion J * ManyBody.placeAt (X := fun _ : S => A) s K *
    zeroColumn (S → A)

/-- The rectangular blank column retains the entire output, including
any registers or reference carried by the suffix. -/
theorem transport_zero_column [Zero A] (M : Matrix R (T → A) ℂ)
    (J : (S → A) ↪ (T → A)) (s : S) (t : T) (K : Matrix A A ℂ)
    (h : ∀ a : A, J (Function.update (0 : S → A) s a) = Function.update (0 : T → A) t a) :
    waitColumn M J s K =
      Matrix.of fun y (_ : Unit) => (M * ManyBody.placeAt (X := fun _ : T => A) t K) y 0 := by
  ext y u
  rw [waitColumn, zeroColumn, Matrix.mul_basisInclusion_apply]
  exact transport_zero_entry M J s t K h y

end FTQCLean.BlankAllocation
