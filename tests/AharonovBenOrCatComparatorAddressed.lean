import FTQCLean.FT.AharonovBenOr.Gadget.Cat.ComparatorAddressed

open FTQCLean.AharonovBenOr.CatLocalCheckCopies
open Addressed

private def allOnes : History.State Nat := ⟨fun _ => true, fun _ => false⟩
private def middle : Slot Nat := ⟨1, 0, 2, ⟨true, false, false⟩⟩
private def schedule : List (Slot Nat) :=
  [cleanSlot 0 (0, 0), middle, cleanSlot 0 (2, 0), cleanSlot 1 (3, 1)]

example : (run allOnes schedule).tape (0, 0) = true := by decide
example : (run allOnes schedule).tape (1, 0) = true := by decide
example : (run allOnes schedule).tape (2, 0) = false := by decide
example : (run allOnes schedule).tape (3, 1) = true := by decide
example : (run allOnes schedule).cat 0 ≠ (run allOnes schedule).cat 1 := by decide
example : (run allOnes schedule).tape (0, 1) = false := by decide

example : (run allOnes [middle, cleanSlot 1 (1, 0)]).tape (1, 0) = true := by decide
