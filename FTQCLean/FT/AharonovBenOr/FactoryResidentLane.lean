/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.PreparedColumn
import FTQCLean.FT.AharonovBenOr.FactoryInitializationCut

/-!
# Initialization of one dit in a resident lane

A bank consists of one lane of dits for every index `i`, next to a live register that is not
touched. A dit of one lane is initialized by an arbitrary Kraus preparation, on the columns where
it is blank. These facts do not depend on the kind of lane; they are used for the lanes of the
preliminary and of the final predicate of the factory.

## Main statements

* `laneHom`, `laneHom_star`: the star-preserving placement at one dit of one lane.
* `blank_basisInclusion`: the blank projector fixes an allocation that leaves the dit blank.
* `onLane_effect`, `onLane_op`: the effect and the operators of the initialization.
* `piKronecker_ite_mul`: a product over the lanes in which one lane carries a further factor.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Chapter 14 (the preparation of ancillas inside the fault-tolerant gadgets).
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactoryResidentLane

open FTQCLean.CircuitGram FTQCLean.RecordedKraus

variable {A I σ X : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype σ] [DecidableEq σ]
variable (p : ℕ) [NeZero p]

local notation "D" => ZMod p
local notation "L" => σ → ZMod p
local notation "Reg" => A × (I → σ → ZMod p)

/-- The placement at the dit `s` of the lane `lane`, with the identity on the live register, is
star preserving. -/
noncomputable def laneHom (lane : I) (s : σ) : Matrix D D ℂ →+* Matrix Reg Reg ℂ :=
  (rightTensorHom A).comp ((addressedHom lane).comp (addressedHom s))

theorem laneHom_star (lane : I) (s : σ) (E : Matrix D D ℂ) :
    laneHom (A := A) p lane s Eᴴ = (laneHom p lane s E)ᴴ := by
  simp only [laneHom, RingHom.comp_apply, addressedHom_star, rightTensorHom_star]

/-- The blank projector of a dit fixes the columns of an allocation in which this dit is blank. -/
theorem blank_basisInclusion (lane : I) (s : σ) (f : X ↪ Reg) (hf : ∀ x, (f x).2 lane s = 0) :
    laneHom (A := A) p lane s (blankProjector (0 : D)) * Matrix.basisInclusion f =
      Matrix.basisInclusion f := by
  apply fixes_basisInclusion
  intro y x
  let P := ManyBody.placeAt (X := fun _ : σ => D) s (blankProjector (0 : D))
  have he : P (y.2 lane) ((f x).2 lane) = (1 : Matrix L L ℂ) (y.2 lane) ((f x).2 lane) :=
    placeAt_blank_column s 0 _ _ (hf x)
  rw [← (laneHom (A := A) p lane s).map_one]
  change ((1 : Matrix A A ℂ) ⊗ₖ ManyBody.placeAt lane P) y (f x) =
    ((1 : Matrix A A ℂ) ⊗ₖ ManyBody.placeAt (X := fun _ : I => L) lane
      (ManyBody.placeAt (X := fun _ : σ => D) s (1 : Matrix D D ℂ))) y (f x)
  rw [ManyBody.placeAt_one (X := fun _ : σ => D), Matrix.kronecker_apply,
    Matrix.kronecker_apply, ManyBody.placeAt_apply, ManyBody.placeAt_apply, he]

/-- The initialization of the dit `s` of the lane `lane` by a Kraus preparation. -/
noncomputable abbrev onLane (lane : I) (s : σ) (K : KrausFamily PUnit D) : KrausFamily Reg Reg :=
  placeFamily (laneHom p lane s) (blankFamily K 0)

theorem onLane_effect (lane : I) (s : σ) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (onLane (A := A) p lane s K).effect = laneHom p lane s (blankProjector (0 : D)) := by
  rw [placeFamily_effect _ (fun M => laneHom_star (A := A) p lane s M), blankFamily_effect hK]

theorem onLane_op (lane : I) (s : σ) (K : KrausFamily PUnit D) (t : K.Index) :
    (onLane (A := A) p lane s K).op t =
      (1 : Matrix A A ℂ) ⊗ₖ ManyBody.placeAt (X := fun _ : I => L) lane
        (FactoryInitialization.inputOp p s (fun a => K.op t a PUnit.unit)) := by
  change (1 : Matrix A A ℂ) ⊗ₖ ManyBody.placeAt (X := fun _ : I => L) lane
      (ManyBody.placeAt (X := fun _ : σ => D) s ((blankFamily K 0).op t)) = _
  unfold FactoryInitialization.inputOp
  apply congrArg (fun M => (1 : Matrix A A ℂ) ⊗ₖ ManyBody.placeAt (X := fun _ : I => L) lane
    (ManyBody.placeAt (X := fun _ : σ => D) s M))
  ext x y
  exact blankFamily_entry K 0 t x y

/-- A factor `M` in front of the program `U` of one lane comes out of the product over the lanes:
the initialization is not commuted through any gate of the lane. -/
theorem piKronecker_ite_mul (lane : I) (U M : Matrix L L ℂ) :
    (Matrix.piKronecker fun i : I => if i = lane then U * M else U) =
      Matrix.piKronecker (fun _ : I => U) * ManyBody.placeAt (X := fun _ : I => L) lane M := by
  rw [ManyBody.placeAt_eq_piKronecker, Matrix.piKronecker_mul]
  apply congrArg Matrix.piKronecker
  funext i
  by_cases h : i = lane
  · subst i
    rw [ite_eq_left rfl, Function.update_self]
  · rw [ite_eq_right h, Function.update_of_ne h, Matrix.mul_one]

end FTQCLean.AharonovBenOr.FactoryResidentLane
