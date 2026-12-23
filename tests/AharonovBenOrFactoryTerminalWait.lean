/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.TerminalPhysicalWait

/-! # Regressions for the physical wait and mixed outcome interface -/

open FTQCLean.AharonovBenOr
open FactoryTerminalPhysicalWait JointPhaseExtractionFault
open Matrix

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

-- The physical report port on the same coordinate is not the data port.
example (x : Fin 7 → ZMod 11) (u : OtherPorts (Fin 7) 11) :
    Function.update (outputSplit.symm (x, u)) (dataAddress (p := 11) 6) 4
      (6, .inl (.raw (some 6))) = u ⟨(6, .inl (.raw (some 6))), by decide⟩ := by
  rw [outputSplit_updateData]
  rfl

private def signedPhase (e : Bool) : Matrix Unit Unit ℂ :=
  Matrix.of fun _ _ => if e then 1 else -1

-- Distinct fine signs do not cancel after coarsening. The logical
-- off-diagonal entry is retained in both columns.
example :
    (reportedReference signedPhase (fun _ => ()) ()).map
        (1 : Matrix (Unit × Bool) (Unit × Bool) ℂ) ((), true) ((), true) = 2 := by
  rw [reportedReference_map_block]
  norm_num [signedPhase, Matrix.mul_apply, conjTranspose_apply, one_apply,
    Fintype.sum_bool, Fintype.sum_unique]

example :
    (reportedReference signedPhase (fun _ => ()) ()).map
        (Matrix.of fun _ _ => (1 : ℂ)) ((), true) ((), false) = 2 := by
  rw [reportedReference_map_block]
  norm_num [signedPhase, Matrix.mul_apply, conjTranspose_apply,
    Fintype.sum_bool, Fintype.sum_unique]

private def selectBit (e : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun r s => if r = e ∧ s = e then 1 else 0

private def correlated : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun r s => if r.1 = r.2 ∧ s.1 = s.2 then 1 else 0

-- For an entangled input, selecting the reference result does not
-- preserve the logical marginal, even though every operator is A ⊗ I.
example :
    (∑ r : Bool, (reportedReference selectBit id true).map correlated (r, false)
      (r, false)) = 0 := by
  rw [reportedReference_logicalEntry]
  norm_num [Matrix.trace, Matrix.diag_apply, KrausFamily.effect, Fintype.sum_bool,
    Matrix.mul_apply, Matrix.conjTranspose_apply, selectBit, correlated]

example :
    (∑ r : Bool, (reportedReference selectBit id true).map correlated (r, true)
      (r, true)) = 1 := by
  rw [reportedReference_logicalEntry]
  norm_num [Matrix.trace, Matrix.diag_apply, KrausFamily.effect, Fintype.sum_bool,
    Matrix.mul_apply, Matrix.conjTranspose_apply, selectBit, correlated]
