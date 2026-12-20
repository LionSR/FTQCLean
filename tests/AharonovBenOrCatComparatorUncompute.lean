import FTQCLean.FT.AharonovBenOr.CatComparatorUncompute

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed

private def zeroState : History.State Unit :=
  ⟨fun _ => false, fun _ => false⟩

private def leaking : NativeSlot Unit :=
  ⟨((), 0), ⟨⟨true, false, false⟩, false, false,
    ⟨false, false, false⟩, false, false⟩⟩

private def clean : NativeSlot Unit :=
  ⟨((), 0), ⟨⟨false, false, false⟩, false, false,
    ⟨false, false, false⟩, false, false⟩⟩

example : (computeCopyUndo zeroState [leaking] [((), 0)] false).2 = false := rfl
example : (computeCopyUndo zeroState [leaking, leaking] [((), 0)] false).2 = true := rfl
example : (computeCopyUndo zeroState [leaking, leaking] [((), 0)] true).2 = false := rfl

example : (computeCopyUndo zeroState [leaking, leaking] [((), 0)] false).1 = zeroState :=
  congrArg Prod.fst (computeCopyUndo_eq _ _ _ _)

example : (computeCopyUndo (paired zeroState fun _ => false)
    [leaking] [((), 0)] false).2 = true := rfl

example : (nativeUndo (nativeRun zeroState [leaking]) [clean]).cat 0 = true := rfl

example : (computeCopyUndo zeroState [leaking] [] false).2 = true := rfl

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed
