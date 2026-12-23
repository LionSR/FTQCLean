import FTQCLean.FT.AharonovBenOr.Gadget.Cat.ComparatorSupport

open FTQCLean.AharonovBenOr.CatLocalCheckCopies
open Addressed

private def allOnes : History.State Nat := ⟨fun _ => true, fun _ => false⟩
private def leftShift : Slot Nat := ⟨0, 0, 2, ⟨true, false, false⟩⟩
private def rightShift : Slot Nat := ⟨1, 0, 4, ⟨false, true, false⟩⟩
private def tapeShift : Slot Nat := ⟨1, 2, 0, ⟨false, false, true⟩⟩
private def cancelLeft : Slot Nat := ⟨2, 0, 5, ⟨true, false, false⟩⟩

example : flipLedger [leftShift, tapeShift, cancelLeft] = [0, 0] := by decide
example : survivingSites [leftShift, tapeShift, cancelLeft] = [] := by decide
example : survivingSites [leftShift, tapeShift, rightShift] = [0, 1] := by decide
example : controlPacketCount [leftShift, tapeShift, rightShift] = 2 := by decide
example : (run allOnes [leftShift]).tape (0, 0) = true ∧
    survivingSites [leftShift] = [0] := by decide
example : (run allOnes [tapeShift]).tape (1, 2) = false ∧
    survivingSites [tapeShift] = [] := by decide

example : (run allOnes [leftShift, cleanSlot 3 (3, 1), tapeShift]).tape (3, 1) = true ↔
    (run allOnes [leftShift, cleanSlot 3 (3, 1), tapeShift]).cat 1 =
      (run allOnes [leftShift, cleanSlot 3 (3, 1), tapeShift]).cat 2 :=
  run_clean_sample_pass_iff allOnes [leftShift] [tapeShift] 3 1 3 rfl
    (by simp [leftShift]) (by simp [tapeShift]) (by decide) (by decide)
