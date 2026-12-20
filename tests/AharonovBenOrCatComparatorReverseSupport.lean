import FTQCLean.FT.AharonovBenOr.CatComparatorReverseSupport

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed

private def zeroState : History.State Unit :=
  ⟨fun _ => false, fun _ => false⟩

private def slot (edge : Nat) (left right tape beforeRight : Bool) : NativeSlot Unit :=
  ⟨((), edge), ⟨⟨left, right, tape⟩, false, beforeRight,
    ⟨false, false, false⟩, false, false⟩⟩

example : (nativeUndo (nativeRun zeroState [slot 0 true false false false])
    [slot 0 false false false false]).cat 0 = true := rfl

example : (nativeUndo (nativeRun zeroState [slot 0 true false false false])
    [slot 0 false false false false]).cat 1 = false := rfl

example : (nativeUndo (nativeRun zeroState [slot 0 false true false false])
    [slot 1 true false false false]).cat 1 = false := rfl

example : (nativeUndo (nativeRun zeroState [slot 0 false false false false])
    [slot 0 false false true false]).tape ((), 0) = true := rfl

example : (nativeUndo (nativeRun zeroState [slot 0 false false false false])
    [slot 0 false false true false]).cat 0 = false := rfl

example : (nativeUndo (nativeRun zeroState [slot 0 false true false false])
    [slot 0 false false false true]).cat 1 = false := rfl

example : (nativeUndo (nativeRun zeroState [slot 0 false true false false])
    [slot 0 false false false true]).cat 2 = false := rfl

private def address (i : Nat) (flip : Bool) : NativeSlot Nat :=
  ⟨(i, 0), ⟨⟨false, false, false⟩, false, false,
    ⟨false, false, false⟩, flip, false⟩⟩

private def spreadExample : History.State Nat :=
  let s : History.State Nat := ⟨fun _ => false, fun _ => false⟩
  nativeUndo (nativeRun s [address 0 false, address 1 false, address 2 false])
    [address 0 false, address 1 false, address 2 true]

example : spreadExample.tape (0, 0) = true ∧ spreadExample.tape (1, 0) = true :=
  ⟨rfl, rfl⟩

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed
