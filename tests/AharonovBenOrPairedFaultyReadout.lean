/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.DestructiveReadout

/-! A reported polynomial word carries the logical label, not its corrupted first dit. -/

open Finset
open FTQCLean.AharonovBenOr FTQCLean.AharonovBenOr.TwoBlockSumBoundary

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def nodes (i : Fin 7) : ZMod 11 := (i.val + 1 : ℕ)

private theorem nodes_inj : Function.Injective nodes := by decide
private theorem nodes_nz : ∀ i, nodes i ≠ 0 := by decide

private def readShift (i : Fin 7) : ZMod 11 := if i = 0 then 5 else 0

/-- The first observed dit is 8, but the reported logical label is 3. -/
example :
    ((fun _ : Fin 7 => (3 : ZMod 11)) + readShift) 0 = 8 ∧
    polynomialReadLabel nodes 2 ((fun _ : Fin 7 => (3 : ZMod 11)) + readShift) = 3 := by
  constructor
  · decide
  · have hx : polynomialLabelKet nodes nodes_nz 2 3 (fun _ => 3) ≠ 0 := by
      have hdeg : 2 < Fintype.card (Fin 7) := by decide
      rw [polynomialLabelKet_constant nodes nodes_inj nodes_nz hdeg]
      simp only [eq_self, ite_true]
      exact polynomialSampleScale_ne_zero nodes nodes_nz 2
    exact polynomialReadLabel_of_error nodes nodes_inj nodes_nz (by decide) hx
      (readoutDistance_of_support nodes nodes_inj (by decide)
        (D := {0}) (by decide) (by decide))

#check decodedReferenceBlock_definite
#check ownedSuccessor_readout_reference
