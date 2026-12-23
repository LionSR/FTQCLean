/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Names.ProgramSemantics
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.BitProgramTerminal

/-!
# Every timed output is also the unique output of a countable code
-/

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

open Turing StateTransition FinitePrecision.BitTime

variable {α β L J : Type} {n m k : ℕ}

def ProgramCode.Output (C : ProgramCode) (x y : Bits) :=
  Nonempty (EvalsTo (TM2.step (fun i => (C.2.2 i).read))
    (atLabel C.2.1 (store x [] [] [])) (some ⟨none, false, store y [] [] []⟩))

theorem ProgramCode.Output.unique {C : ProgramCode} {x y z : Bits}
    (h : C.Output x y) (g : C.Output x z) : y = z := by
  obtain ⟨a⟩ := h
  obtain ⟨b⟩ := g
  have he := LevelReduction.CircuitCode.terminal_unique a b rfl rfl
  exact congrArg (fun s : State (Fin C.1) => s.stk Lane.main) he

theorem program_outputs (B : FinitePrecision.BitTime.Block) {x y : Bits}
    (h : Nonempty (TM2OutputsInTime B.bundle x (some y) n)) :
    (program B).Output x y := by
  have hi : initList B.bundle x = atLabel (some B.entry) (store x [] [] []) := by
    rw [← closed_stack]
    rfl
  have he : haltList B.bundle y =
      (⟨none, false, store y [] [] []⟩ : State (Option B.Lab)) := by
    rw [← closed_stack]
    rfl
  unfold TM2OutputsInTime at h
  rw [Option.map_some, hi, he] at h
  obtain ⟨w⟩ := h
  exact ⟨renamed (Fintype.equivFin (Option B.Lab)) w.toEvalsTo⟩

end

end FTQCLean.AharonovBenOr.GateNames
