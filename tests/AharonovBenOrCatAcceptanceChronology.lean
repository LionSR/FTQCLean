import FTQCLean.FT.AharonovBenOr.CatAcceptanceChronology

open FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.CatLocalCheckCopies
open FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed
open FTQCLean.AharonovBenOr.CatAcceptanceLanes (Fault)

private def stepWord : History.State Nat := ⟨fun i => i != 0, fun _ => false⟩
private def zeroWord : History.State Nat := ⟨fun _ => false, fun _ => false⟩
private def samples : List (Slot Nat) := [cleanSlot 0 (0, 0), cleanSlot 0 (1, 0)]
private def flipTape : Slot Nat := ⟨0, 0, 4, ⟨false, false, true⟩⟩
private def flipControlLate : Slot Nat := ⟨1, 0, 4, ⟨false, true, false⟩⟩

example : OnceWritten samples 0 0 := by
  refine ⟨[], [cleanSlot 0 (1, 0)], cleanSlot 0 (0, 0), rfl, rfl, rfl, ?_, ?_⟩
  · simp
  · simp [cleanSlot]

example : tapeFaultLanes [flipTape, cleanSlot 0 (1, 0)] 0 = [0] := by decide

example : decision (run stepWord samples) [0, 1] [0] [] = false := by decide

example : decision (run stepWord [flipTape, cleanSlot 0 (1, 0)]) [0, 1] [0] [] =
    false := by decide

example : decision (run stepWord [flipTape, cleanSlot 0 (1, 0)]) [0, 1] [0]
    ([⟨1, none⟩] : List (Fault Nat)) = true := by decide

example : decision (run zeroWord [cleanSlot 0 (0, 0), flipControlLate]) [0, 1] [0] [] =
    true := by decide

example : unequalEdges (run zeroWord [cleanSlot 0 (0, 0), flipControlLate]) [0] =
    [0] := by decide

example : tapeFaultLanes [cleanSlot 0 (0, 0), flipControlLate] 0 = [] := by decide

example : (flipLedger [cleanSlot 0 (0, 0), flipControlLate]) = [1] := by decide

example : candidateEdges [cleanSlot 0 (0, 0), flipControlLate] = [1, 0] := by decide
