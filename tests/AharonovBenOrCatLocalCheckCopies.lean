import FTQCLean.FT.AharonovBenOr.Gadget.Cat.LocalCheckCopies

open FTQCLean.AharonovBenOr.CatLocalCheckCopies

example : edgeOrder 5 = [0, 2, 4, 1, 3] := rfl

example : ((edgeOrder 3).foldl (compareStep (fun k => k == 1)) (fun k => k == 1))
    2 = true := rfl

example : cleanCheck 5 (fun _ => true) = true := rfl

example : cleanCheck 5 (fun k => k != 3) = false := rfl

-- One dirty tape disables only that copy's local operation.
example :
    List.ofFn (n := 3) (routeX
      (checkLayer 2 (fun (i : Fin 3) k => !(i.val == 1 && k == 0)) (fun _ => false))
      (fun _ => true) (fun _ => false)) = [true, false, true] := rfl

-- Broadcasting the same dirty tape disables all three operations.
example :
    List.ofFn (n := 3) (routeX
      (checkLayer 2 (fun (_ : Fin 3) k => k != 0) (fun _ => false))
      (fun _ => true) (fun _ => false)) = [false, false, false] := rfl

-- A check completed before a shared cat fault does not certify the new cat.
example :
    cleanCheck 2 (fun _ => false) = true ∧
      cleanCheck 2 (fun k => k == 1) = false := ⟨rfl, rfl⟩
