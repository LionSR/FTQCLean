import FTQCLean.FT.AharonovBenOr.Gadget.Readout.ProbabilisticSimulation

open FTQCLean.AharonovBenOr FTQCLean.AharonovBenOr.Labels

-- Keep output wires on both sides of the physical partition.
def splitMask : Unit → Labels 3 1 := fun _ i => i == 1

example : Sparse 1 (splitMask ()) := by
  unfold Sparse
  decide

example : majority (m := 3) (r := 1) (fun i => i != 1) = true := by decide

example :
    (basisPartition splitMask (fun _ i => i != 1)).1 =
      (basisPartition splitMask (repeated 1 (fun _ => true))).1 := by
  ext a
  obtain ⟨⟨u, i, v⟩, h⟩ := a
  change (i == 1) = false at h
  change (!(i == 1)) = true
  simp [h]
