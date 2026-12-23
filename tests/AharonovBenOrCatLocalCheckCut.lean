import FTQCLean.FT.AharonovBenOr.Gadget.Cat.LocalCheckCut

open FTQCLean.AharonovBenOr.CatLocalCheckCopies

-- A fault after both edge comparisons leaves their recorded bits true.
example :
    ([0, 1] : List Nat).all
      (runCompareCut [0, 1] [] (fun _ => false) (fun i => i == 1) (fun _ => false)) =
        true := rfl

-- The same fault after the first comparison is detected by the second.
example :
    ([0, 1] : List Nat).all
      (runCompareCut [0] [1] (fun _ => false) (fun i => i == 1) (fun _ => false)) =
        false := rfl

-- Both controls on edge 1 flipped after edges 0 and 2 have been sampled.
-- The one remaining comparison agrees despite a nonconstant final word.
example :
    (edgeOrder 3).all
      (runCompareCut [0, 2] [1] (fun _ => false) (pairShift 1 true true) (fun _ => false)) =
        true := rfl

example : cleanCheck 3 (pairShift 1 true true) = false := rfl

-- A dirty shared control can change two independent comparisons in a suffix.
example :
    ([0, 1, 2] : List Nat).map
      (runCompareCut [] [0, 1, 2] (fun _ => true) (pairShift 1 true false) (fun _ => false)) =
        [false, false, true] := rfl

-- Comparison parity acts on an existing bit rather than overwriting it.
example :
    runCompareCut [0] [1] (fun _ => false) (fun i => i == 1) (fun _ => true) 1 =
      true := rfl
