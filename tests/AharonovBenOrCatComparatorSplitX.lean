import FTQCLean.FT.AharonovBenOr.Gadget.Cat.ComparatorSplitX

open FTQCLean.AharonovBenOr.CatLocalCheckCopies.SplitX

example : compareSplit ⟨true, true, false⟩ ⟨true, false, false⟩ =
    ⟨false, true, true⟩ := by decide

example : compareSplit ⟨false, false, false⟩ ⟨true, false, false⟩ =
    ⟨true, false, false⟩ := by decide

example : compareSplit ⟨true, true, false⟩ ⟨true, true, false⟩ =
    ⟨false, false, false⟩ := by decide

example : compareSplit ⟨true, true, false⟩ ⟨true, false, true⟩ =
    ⟨false, true, false⟩ := by decide

example : compareSplit ⟨true, false, true⟩ ⟨false, true, false⟩ =
    ⟨true, true, true⟩ := by decide

example : compareSplit ⟨false, false, false⟩ ⟨false, true, false⟩ ≠
    translate (compare ⟨false, false, false⟩) ⟨false, true, false⟩ := by decide

example : compareSplit ⟨true, true, false⟩ ⟨false, true, false⟩ ≠
    compare (translate ⟨true, true, false⟩ ⟨false, true, false⟩) := by decide

example : gateCut ⟨true, true, false⟩ ⟨true, false, false⟩ 0 ≠
    gateCut ⟨true, true, false⟩ ⟨true, false, false⟩ 2 := by decide

example : gateCut ⟨false, false, false⟩ ⟨true, false, false⟩ 3 ≠
    gateCut ⟨false, false, false⟩ ⟨true, false, false⟩ 4 := by decide
