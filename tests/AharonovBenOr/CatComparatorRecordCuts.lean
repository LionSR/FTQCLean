import FTQCLean.FT.AharonovBenOr.CatComparatorRecordCuts

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed

private def zeroState : History.State Unit :=
  ⟨fun _ => false, fun _ => false⟩

private def leaking : NativeSlot Unit :=
  ⟨((), 0), ⟨⟨true, false, false⟩, false, false,
    ⟨false, false, false⟩, false, false⟩⟩

private def cross (es : List (RecordEvent Unit)) : Int :=
  recordTraceCoefficient (retainedSamples (paired zeroState fun _ => false) es)
    (retainedSamples zeroState es) (-7)

example : cross [.apply leaking, .copy ((), 0), .apply leaking] = 0 := rfl

example : cross [.apply leaking, .apply leaking, .copy ((), 0)] = -7 := rfl

example : cross [.apply leaking, .copy ((), 1)] = -7 := rfl

example : cross [.apply leaking, .copy ((), 1), .copy ((), 0)] = 0 := rfl

example : cross [.apply leaking, .apply leaking] = -7 := rfl

example : sampledDifferences (fun k : Unit × Nat => k.2 == 0)
    [.copy ((), 0), .apply leaking, .copy ((), 0)] = [true, false] := rfl

example : retainedSamples zeroState (allCopies [leaking, leaking]) = [false, true] := rfl

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed
