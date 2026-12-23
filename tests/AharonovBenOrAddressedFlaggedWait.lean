/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.AddressedFlaggedWait

/-! The device basis distinguishes an addressed dit from its untouched spectators. -/

open Matrix FTQCLean.AharonovBenOr FTQCLean.AharonovBenOr.RecoveryFaultLocations
open scoped Matrix Kronecker

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private abbrev S := PrivateReports.Site (Fin 1) 2
private abbrev C := S → ZMod 2

/-- All other physical coordinates are restored by the one-site split. -/
example (s : S) (x : C) (t : S) : (waitSplit s).symm (waitSplit s x) t = x t :=
  congrFun ((waitSplit s).symm_apply_apply x) t

/-- A changed untouched site cannot be mistaken for an addressed jump. -/
example {u : ℕ} (e : Fin u ≃ Bool × C) (d : Fin 2 ≃ ZMod 2) (s t : S) (h : t ≠ s)
    (i j : Fin u) (hne : (e i).2 t ≠ (e j).2 t) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    waitLocalOp s d e A i j = 0 := by
  change ((1 : Matrix Bool Bool ℂ) (e i).1 (e j).1) *
      ManyBody.placeAt (X := fun _ : S => ZMod 2) s (A.submatrix d.symm d.symm)
        (e i).2 (e j).2 = _
  rw [ManyBody.placeAt_apply, ite_eq_right (fun hall => hne (hall t h)), mul_zero]

/-- At the scheduled ideal wait not even the external reference changes. -/
example {u : ℕ} (e : Fin u ≃ Bool × C) (d : Fin 2 ≃ ZMod 2) (s : S) :
    waitLocalOp s d e (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  rw [waitLocalOp_ideal]
  change ((1 : Matrix Bool Bool ℂ) ⊗ₖ (1 : Matrix C C ℂ)).submatrix e e = 1
  rw [one_kronecker_one, submatrix_one_equiv]
