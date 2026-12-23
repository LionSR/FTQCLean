/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ChargedWeylTail

/-! # Phase headroom regressions for the charged Aharonov–Ben-Or tail -/

open FTQCLean.AharonovBenOr
open RecoveryFaultSets FactoryChargedWeylTail JointPhaseExtractionFault

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private abbrev W := Fin 7 → ZMod 11
private def z : W := Pi.single 3 2

-- For the published length seven (degree two), the phase radius is one.
example : phaseBudget ({3} : Finset (Fin 7)) z = 1 := by decide
example : ¬ phaseBudget ({4} : Finset (Fin 7)) z ≤ 1 := by decide
example : phaseBudget (∅ : Finset (Fin 7)) z = 1 := by decide

-- Every phase value at the coincident wire is permitted, including
-- zero, and actual cancellation is not a requirement.
example (t : ZMod 11) :
    hammingNorm (Pi.single (3 : Fin 7) t + z) ≤ 1 := by
  exact (weight_add_single_le 3 t z).trans (by decide)

-- The algebraic phase conjugation is independent of the reference.
example (v : Fin 2 × W → ℂ) :
    dataWeyl 0 (-z) (dataWeyl 0 z v) = v := by
  rw [dataWeyl_phase_dataWeyl, neg_add_cancel]
  funext y
  simp [dataWeyl]
