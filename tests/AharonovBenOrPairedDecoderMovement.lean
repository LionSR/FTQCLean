/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.DecoderMovement

/-! # Regressions for moving the decoder at a shared native SUM -/

open scoped BigOperators Matrix
open Finset
open FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.TwoBlockSumBoundary

namespace FTQCLean.AharonovBenOr.Tests

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- A control-only unit shift in a four-site code block, at the third
coordinate. -/
def lateControl : QuditPauli 3 (Wire (Fin 4)) :=
  pairWeyl (fun i => if i = 2 then 1 else 0) 0 0 0

example :
    (propagate (List.finRange 4) lateControl).x (some (), (2 : Fin 4)) = 1 := by
  rw [(complete_components (List.finRange 4) (List.nodup_finRange 4)
    List.mem_finRange lateControl (2 : Fin 4)).1]
  change (0 : ZMod 3) + (if (2 : Fin 4) = 2 then 1 else 0) = 1
  simp

/-- Three retained columns do not excuse discarding a mark at the fourth
column (here the excluded element is indexed by 2). -/
example :
    ¬ (propagate (List.finRange 4) lateControl).support ⊆
      region ((univ : Finset (Fin 4)).erase 2) := by
  intro h
  have hbad := controlShift_forces_target_column
    (List.finRange 4) (List.nodup_finRange 4) List.mem_finRange lateControl (2 : Fin 4)
    (by change (0 : ZMod 3) = 0; rfl)
    (by change (if (2 : Fin 4) = 2 then (1 : ZMod 3) else 0) ≠ 0; simp)
    _ h
  simp at hbad

/-- Summing new labels can agree even though the weights on any fixed
new label do not match. This guards against conditioning on that label
when comparing the two decoder placements. -/
example :
    (∑ j : Bool, recoveryReduced (fun (_ _ : Unit) => if j then 1 else 0)) =
      (∑ j : Bool, recoveryReduced (fun (_ _ : Unit) => if j then 0 else 1)) ∧
    recoveryReduced (fun (_ _ : Unit) => (1 : ℂ)) ≠
      recoveryReduced (fun (_ _ : Unit) => (0 : ℂ)) := by
  constructor
  · simp [add_comm]
  · intro h
    have he := congrFun (congrFun h ()) ()
    simp at he

end FTQCLean.AharonovBenOr.Tests
