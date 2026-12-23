/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.DitOccurrenceBudget
/-! # Regression checks for physically marked dit locations -/

open FTQCLean.AddressedFaultSupport
open FTQCLean.AharonovBenOr.RecoveryFaultLocations
open FTQCLean.AharonovBenOr

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private abbrev Port := PrivateReports.Site (Fin 3) 11
private def g : Gate (fun _ : Port => ZMod 11) := waitGate (0, .inr 0)
private def marked : Step (fun _ : Port => ZMod 11) := .replaced g g.op g.supported

-- Leaving a matrix unchanged does not unmark its location.
example : replacementCount [marked, .ideal g, marked] = 2 := rfl
example : ¬ replacementCount [marked, marked] ≤ 1 := by decide

-- Two faulty time positions can occupy only one spatial lane.
example : ((faultPorts [marked, .ideal g, marked]).image Prod.fst).card = 1 := by
  simp [marked, g, faultPorts, waitGate]

-- A zero charge really restores the full scheduled operator.
example : evalHistory [.ideal g, .ideal g] = eval [g, g] := by
  exact evalHistory_eq_eval_of_replacementCount_eq_zero _ rfl
