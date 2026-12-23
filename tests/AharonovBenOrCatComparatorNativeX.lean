import FTQCLean.FT.AharonovBenOr.Gadget.Cat.ComparatorNativeX

open FTQCLean.AharonovBenOr.CatLocalCheckCopies.SplitX

private def midX : NativeX :=
  ⟨⟨true, false, false⟩, false, false, ⟨false, false, false⟩, false, false⟩

private def cancelX : NativeX := { midX with notLeftBefore := true }
private def lateX : NativeX :=
  {midX with first := ⟨false, false, false⟩, notLeftAfter := true}
private def tapeX : NativeX :=
  {midX with first := ⟨false, false, true⟩, second := ⟨false, false, true⟩}

example : (midX.eval ⟨false, false, false⟩).tape = false ∧
    (midX.eval ⟨true, true, false⟩).tape = true := by decide
example : (cancelX.eval ⟨false, false, false⟩).tape = true ∧
    (cancelX.eval ⟨true, true, false⟩).tape = true := by decide
example : cancelX.controlFaultCount = 2 ∧ cancelX.outputChangeCount = 0 := by decide
example : lateX.leftShift = midX.leftShift ∧ lateX.leakBit ≠ midX.leakBit := by decide
example : tapeX.controlFaultCount = 0 ∧ tapeX.leakBit = false := by decide
example : (tapeX.eval ⟨true, true, true⟩).tape = false := by decide
example : (midX.eval (invertControls ⟨false, true, true⟩)).tape ≠
    (midX.eval ⟨false, true, true⟩).tape :=
  (midX.tape_different_iff _).mpr rfl
