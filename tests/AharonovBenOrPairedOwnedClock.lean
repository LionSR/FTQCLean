import FTQCLean.FT.AharonovBenOr.Gadget.Paired.RecoveryError

/-! Regression tests for ownership of repeated and shared physical columns. -/
open Finset
open FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.RecoveryFaultSets
open FTQCLean.AharonovBenOr.TwoBlockSumBoundary

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev Order := [false, false, true]
private abbrev at0 : SUMClock Bool 5 Order := ⟨0, by decide⟩
private abbrev at1 : SUMClock Bool 5 Order := ⟨1, by decide⟩
private abbrev at2 : SUMClock Bool 5 Order := ⟨2, by decide⟩

variable (s : Bool → OwnedRecovery.NativeSchedule Bool 5)
variable (clock : PairedClock s Order ↪ PairedClock s Order)

example : sumEmbedding clock at0 ≠ sumEmbedding clock at1 := by
  intro h
  have he := (sumEmbedding clock).injective h
  exact (by decide : (at0 : SUMClock Bool 5 Order) ≠ at1) he

example : sumDrawColumns clock {sumEmbedding clock at1} = {false} := by
  obtain ⟨_, h⟩ := sumDrawColumns_singleton_gate clock at1
  exact h

example : sumDrawColumns clock {sumEmbedding clock at2} = {true} := by
  obtain ⟨_, h⟩ := sumDrawColumns_singleton_gate clock at2
  exact h

example (u : (s true).Clock) :
    sumDraw clock {(pairedIncoming clock).tag true u} = ∅ :=
  sumDraw_singleton_input clock true u

