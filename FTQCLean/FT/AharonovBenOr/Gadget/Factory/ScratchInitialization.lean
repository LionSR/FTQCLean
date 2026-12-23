/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.InitializationCut
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.FinalFault

/-!
# Initialization of the controlled-swap scratch

This fault occurs after the paired predicate has produced its flags.
The actual elementary swap gate absorbs the initialized input, and
the recorded result includes any dirty output scratch.
-/

open Matrix
namespace FTQCLean.AharonovBenOr.FactoryInitialization

open AddressedFaultSupport (eval)
open ElementaryReplacement (coordinates)
open PreparedFactory
open FactoryProbes (Word)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

private noncomputable def scratchFirstTouch (i : I) :
    FirstTouch p id (ElementarySwap.addressedSteps p (coordinates I)) (i, none) :=
  Classical.choice (FirstTouch.exists_of_mem p id _ _
    (ElementarySwap.addressedSteps_touches_scratch p (coordinates I) i (by simp [coordinates])))

/-- This cut uses the literal first gate on the scratch, in the actual
coordinate ordering of the existing swap schedule. -/
noncomputable def swapScratchInitialization (i : I) (a : ZMod p → ℂ) :
    FinalFactoryFault.SwapCut (I := I) p :=
  let f := scratchFirstTouch p i
  ⟨f.before, f.gate, f.after, f.cut, f.replacement a, f.replacement_supported a⟩

/-- Insert the dirty scratch at the blank attachment inside the
actual swap stage, followed by the literal ideal swap and report.
The operator identity proves equality of the whole recorded branch. -/
theorem swapScratchInitialization_eq (C D : Set (Word I p)) (i : I)
    (a : ZMod p → ℂ) (report : Word I p) :
    FinalFactoryFault.swapBranchWithProgram (R := R) p C D
      (eval (ElementarySwap.addressedSteps p (coordinates I)) * inputOp p (i, none) a) report =
    FinalFactoryFault.branch p C D (.swap (swapScratchInitialization p i a)) report := by
  rw [FinalFactoryFault.branch_swap_eq_program]
  have h := (scratchFirstTouch p i).eval_replacement a
  rw [List.map_id, List.map_id, List.map_id] at h
  rw [h]
  rfl

end FTQCLean.AharonovBenOr.FactoryInitialization
