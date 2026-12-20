import FTQCLean.FT.AharonovBenOr.CatAcceptanceLanes

open FTQCLean.AharonovBenOr.CatAcceptanceLanes

example : samplePrefixes true [(true, false), (true, true), (true, false)] =
    [true, false, false] := by decide

example : samplePrefixes true [(true, false), (true, true), (false, false)] =
    [true, false, false] := by decide

example : finalPrefix true [(true, true), (false, false)] =
    finalPrefix true [(true, false), (false, false)] := by decide

example : unanimous ([⟨1, none⟩] : List (Fault Nat)) [0, 1] [true, false] =
    false := by decide

example : unanimous ([⟨1, none⟩] : List (Fault Nat)) [1, 1] [true, false] =
    true := by decide

example : unanimous ([⟨0, none⟩, ⟨1, some 1⟩] : List (Fault Nat)) [0, 1] [true, false] =
    true := by decide

example : unanimous ([⟨0, none⟩, ⟨0, none⟩] : List (Fault Nat)) [0, 1] [true, true] =
    true := by decide

example : unanimous ([⟨0, none⟩] : List (Fault Nat)) [0, 1] [true, true] =
    false := by decide

example : unanimous ([] : List (Fault Nat)) [0, 1] [true] =
    true ∧ unanimous ([] : List (Fault Nat)) [0, 1] [false] = false := by decide

example : deliver (unanimous ([⟨1, none⟩] : List (Fault Nat)) [0, 1] [false])
    (3 : Nat) 5 = 5 := by decide
