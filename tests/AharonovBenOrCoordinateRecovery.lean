import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CoordinateRecovery

open FTQCLean.AddressedFaultSupport
open FTQCLean.AharonovBenOr.FeedbackGate
open FTQCLean.AharonovBenOr.CoordinateRecovery

namespace AharonovBenOrCoordinateRecoveryTests

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def input : Basis (Fin 2) 5
  | (i, .data) => if i = 0 then 2 else 1
  | (i, .replacement) => if i = 0 then 4 else 3
  | (_, .correction) => 1
  | (i, .reject) => if i = 0 then 0 else 1
  | (_, .work) => 0

private def clean : Basis (Fin 2) 5 :=
  schedulePerm (recoverySchedule [0, 1]) input

/- The first coordinate accepts and adds the supplied correction.
The second rejects and exchanges the actual resident sites. -/
example : clean (0, .data) = 3 ∧ clean (0, .replacement) = 4 ∧
    clean (1, .data) = 3 ∧ clean (1, .replacement) = 1 ∧
    clean (0, .work) = 0 ∧ clean (1, .work) = 0 := by decide

/- The X shift follows the very first SUM and touches its data target.
The remainder of the schedule runs with its original ports and order. -/
private def faulty : Basis (Fin 2) 5 :=
  let gs := recoverySchedule (p := 5) ([0, 1] : List (Fin 2))
  schedulePerm (gs.take 1 ++ [.shift (0, .data) 1] ++ gs.drop 1) input

example : faulty (0, .data) = 4 ∧ ∀ t, faulty (1, t) = clean (1, t) := by decide

/- The first gate's error region does grow through touching gates.
The rest of the block leaves the enclosing lane invariant. -/
set_option maxRecDepth 2048 in
example : forward ((addressedSchedule (p := 5) ([0, 1] : List (Fin 2))).drop 1)
    {(0, .correction), (0, .data)} = laneSites 0 := by decide

end AharonovBenOrCoordinateRecoveryTests
