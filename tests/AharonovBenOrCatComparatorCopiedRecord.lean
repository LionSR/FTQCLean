import FTQCLean.FT.AharonovBenOr.CatComparatorCopiedRecord

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed

private def zeroState : History.State Unit :=
  ⟨fun _ => false, fun _ => false⟩

private def leaking : NativeSlot Unit :=
  ⟨((), 0), ⟨⟨true, false, false⟩, false, false,
    ⟨false, false, false⟩, false, false⟩⟩

private def clean : NativeSlot Unit :=
  ⟨((), 0), ⟨⟨false, false, false⟩, false, false,
    ⟨false, false, false⟩, false, false⟩⟩

example : copiedRecord zeroState [leaking, leaking] = [false, true] := rfl

example : copiedRecord (paired zeroState fun _ => false) [leaking, leaking] =
    [true, true] := rfl

example : (nativeRun (paired zeroState fun _ => false) [leaking, leaking]).tape =
    (nativeRun zeroState [leaking, leaking]).tape :=
  final_tape_double _ _

example : recordTraceCoefficient (copiedRecord (paired zeroState fun _ => false)
    [leaking, leaking]) (copiedRecord zeroState [leaking, leaking]) (-7 : Int) = 0 := rfl

example : recordTraceCoefficient (copiedRecord (paired zeroState fun _ => false)
    [clean, clean]) (copiedRecord zeroState [clean, clean]) (-7 : Int) = -7 := rfl

example : copiedDifference (fun _ => true) [leaking, leaking] = [false, true] := rfl

example : copiedRecord (paired zeroState fun _ => false) [clean, leaking] ≠
    copiedRecord zeroState [clean, leaking] := by decide

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed
