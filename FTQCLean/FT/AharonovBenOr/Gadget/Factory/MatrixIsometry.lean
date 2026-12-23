/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.MatrixIsometry
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.TerminalClock

/-!
# Isometries in the native polynomial factory layouts

The same lift does three jobs: carry untouched quantum registers,
change coordinate layout by equivalences, and implement local matrix
placement before the original flag projection. No Hilbert-space factor
is measured when changing its layout.
-/

open Matrix Finset
open scoped Matrix Kronecker

namespace FTQCLean.AharonovBenOr.FactoryProbes

open FTQCLean.CircuitGram

variable {A B S X Y : Type}

theorem lift_isometry [Fintype B] [Finite S] [Fintype Y]
    [DecidableEq S] [DecidableEq A] [DecidableEq X]
    {M : Matrix B A ℂ} (src : X ≃ A × S) (dst : Y ≃ B × S) (hM : Mᴴ * M = 1) :
    (lift M src dst)ᴴ * lift M src dst = 1 := by
  let : Fintype S := Fintype.ofFinite S
  unfold lift
  apply isometry_reindex dst src
  rw [gram_tensorIdentity, hM, Matrix.one_kronecker_one]

theorem lift_conjTranspose [DecidableEq S] (M : Matrix B A ℂ)
    (src : X ≃ A × S) (dst : Y ≃ B × S) :
    (lift M src dst)ᴴ = lift Mᴴ dst src := by
  simp only [lift, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

theorem lift_one [DecidableEq S] [DecidableEq A] [DecidableEq X] (src : X ≃ A × S) :
    lift (1 : Matrix A A ℂ) src src = 1 := by
  rw [lift, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

end FTQCLean.AharonovBenOr.FactoryProbes

namespace FTQCLean.AharonovBenOr.FactoryTerminalClock

open PreparedFactory FTQCLean.CircuitGram
open FactoryProbes (lift_conjTranspose lift_one)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "D" => ZMod p
local notation "Work" => TailOutput R I p
local notation "TRef" => TailReference R I p
local notation "Site" => ElementarySwap.Site I

local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype Work := inferInstance
local instance : Fintype (PairedReplacement.Spectator TRef I p) := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq (PairedReplacement.Live TRef I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Output TRef I p) := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance : DecidableEq (PairedReplacement.Spectator TRef I p) :=
  FinalFactoryFault.finalDecEqRest p

omit [Fintype R] in
theorem portOp_star (s : Site) (E : Matrix D D ℂ) :
    (portOp p (R := R) s E)ᴴ = portOp p s Eᴴ := by
  rw [portOp, portOp, FinalFactoryFault.workOp, FinalFactoryFault.workOp,
    lift_conjTranspose, Matrix.conjTranspose_submatrix, ManyBody.placeAt_conjTranspose]

/-- The actual selected, spare, flag or scratch port gives a unital
matrix homomorphism on the physical output basis. -/
noncomputable def portRingHom (s : Site) : Matrix D D ℂ →+* Matrix Work Work ℂ where
  toFun := portOp p s
  map_zero' := by
    ext x y
    rw [portOp, FinalFactoryFault.workOp_apply]
    simp [ManyBody.placeAt_apply]
  map_one' := by
    rw [portOp, ManyBody.placeAt_one, FinalFactoryFault.workOp, Matrix.submatrix_one_equiv,
      lift_one]
  map_add' E F := by
    ext x y
    simp only [portOp, FinalFactoryFault.workOp_apply, ManyBody.placeAt_add,
      Matrix.add_apply, add_mul]
  map_mul' E F := by
    unfold portOp
    rw [ManyBody.placeAt_mul, FinalFactoryFault.workOp_mul]

/-- Completeness of an arbitrary local family is its original local
effect identity carried through the actual addressed port. -/
theorem portFamily_isTP (s : Site) {K : KrausFamily D D} (hK : K.IsTP) :
    (placeFamily (portRingHom (R := R) p s) K).IsTP :=
  placeFamily_isTP _ (fun E => (portOp_star (R := R) p s E).symm) hK

end FTQCLean.AharonovBenOr.FactoryTerminalClock
