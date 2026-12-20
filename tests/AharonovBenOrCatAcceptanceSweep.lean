import FTQCLean.FT.AharonovBenOr.CatAcceptanceSweep

open FTQCLean.AharonovBenOr.CatLocalCheckCopies
open FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed
open FTQCLean.AharonovBenOr.CatAcceptanceLanes

private def clean : Nat → Nat → Nat × SplitX.Wires :=
  fun _ _ => (0, ⟨false, false, false⟩)

private def flat : History.State Nat := ⟨fun _ => false, fun _ => false⟩

private def wall : History.State Nat := ⟨fun i => decide (2 ≤ i), fun _ => false⟩

private def late (j e : Nat) : Nat × SplitX.Wires :=
  if j = 1 ∧ e = 2 then (4, ⟨false, true, false⟩) else clean j e

private def overbudget : List (Fault Nat) := [⟨0, none⟩, ⟨1, none⟩]

example : decision (run flat (sweepHistory [0, 1] [0, 1, 2] clean)) [0, 1] [0, 1, 2] [] =
    true := rfl

example : decision (run wall (sweepHistory [0, 1] [0, 1, 2] clean)) [0, 1] [0, 1, 2] [] =
    false := rfl

example : decision (run wall (sweepHistory [0, 1] [0, 1, 2] clean)) [0, 1] [0, 1, 2] overbudget =
    true := rfl

example : disagreements (run wall (sweepHistory [0, 1] [0, 1, 2] clean)).cat 3 false =
    [2,3] := rfl

example : disagreements (run wall (sweepHistory [0, 1] [0, 1, 2] clean)).cat 3 true =
    [0,1] := rfl

example : decision (run flat (sweepHistory [0, 1] [0, 1, 2] late)) [0, 1] [0, 1, 2] [] =
    true := rfl

example : disagreements (run flat (sweepHistory [0, 1] [0, 1, 2] late)).cat 3 false =
    [3] := rfl

example : badLanes (sweepHistory [0, 1] [0, 1, 2] late) [] = [1] := rfl

example : controlPacketCount (sweepHistory [0, 1] [0, 1, 2] late) = 1 := rfl

example : flipLedger (sweepHistory [0, 1] [0, 1, 2] late) = [3] := rfl

example :
    ∃ b, (disagreements (run flat (sweepHistory [0, 1] (List.range 3) late)).cat 3 b).length ≤ 2 :=
  accepted_cat_distance_joint_budget flat [0, 1] 3 0 late [] (by decide)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (by decide) rfl

#print axioms accepted_clean_cut
#print axioms accepted_cat_distance_joint_budget
#print axioms disagreements_le_of_suffix
