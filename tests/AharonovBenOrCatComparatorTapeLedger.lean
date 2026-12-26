import FTQCLean.FT.AharonovBenOr.CatComparatorTapeLedger

open FTQCLean.AharonovBenOr.CatLocalCheckCopies
open Addressed SplitX

private def start : History.State Nat := ⟨fun _ => false, fun _ => false⟩
private def odd : NativeX :=
  ⟨⟨true, false, false⟩, false, false, ⟨false, false, false⟩, false, false⟩
private def a : NativeSlot Nat := ⟨(0, 0), odd⟩
private def b : NativeSlot Nat := ⟨(1, 0), odd⟩
private def zero : Nat × Nat → Bool := fun _ => false

example : leakLedger zero [a] (0, 0) = true := by decide
example : leakLedger zero [a, a] (0, 0) = false := by decide
example : leakLedger zero [a, b] (0, 0) = true ∧
    leakLedger zero [a, b] (1, 0) = true := by decide
example : (nativeRun start [a, a]).tape (0, 0) =
    (nativeRun (paired start zero) [a, a]).tape (0, 0) := by decide
example : (nativeRun start [a, b]).tape (1, 0) ≠
    (nativeRun (paired start zero) [a, b]).tape (1, 0) := by decide
example : (nativeRun (paired start zero) [a, b]).cat 0 =
    !(nativeRun start [a, b]).cat 0 := by decide
example : leakLedger (fun k => k == (0, 0)) [a] (0, 0) = false := by decide
