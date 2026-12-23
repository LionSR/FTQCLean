import FTQCLean.FT.AharonovBenOr.Gadget.Cat.LocalCheckHistory

open FTQCLean.AharonovBenOr.CatLocalCheckCopies.History

private def zero : State Nat := ⟨fun _ => false, fun _ => false⟩

private def separateCopies : List (Event Nat) :=
  [.sample 0 0, .sample 1 1, .sample 0 1, .sample 1 0, .scratchX 0 1, .scratchX 1 0]

example : (run zero separateCopies).tape (0, 1) = false ∧
    (run zero separateCopies).tape (1, 0) = false := by decide

example : StableSample separateCopies 0 0 := by
  refine ⟨[], [.sample 1 1, .sample 0 1, .sample 1 0, .scratchX 0 1, .scratchX 1 0], rfl,
    ?_, ?_, ?_, ?_⟩ <;> simp [separateCopies, Event.avoidsTape, Event.avoidsCat]

example : StableSample separateCopies 1 1 := by
  refine ⟨[.sample 0 0], [.sample 0 1, .sample 1 0, .scratchX 0 1, .scratchX 1 0], rfl,
    ?_, ?_, ?_, ?_⟩ <;> simp [separateCopies, Event.avoidsTape, Event.avoidsCat]

private def shared : List (Event Nat) := [.sample 0 0, .catX 0, .sample 1 0, .sample 2 0]

example : (run zero shared).tape (0, 0) = true ∧
    (run zero shared).tape (1, 0) = false ∧ (run zero shared).tape (2, 0) = false := by decide

example : (run zero [.sample 0 0, .catX 0]).tape (0, 0) = true ∧
    (run zero [.sample 0 0, .catX 0]).cat 0 ≠ (run zero [.sample 0 0, .catX 0]).cat 1 := by decide

example : (run zero [.sample 0 0, .sample 0 0]).tape (0, 0) = false := by decide
