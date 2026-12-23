/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.TwoBlockSumBoundary

/-! Exact control/target sign and location tests over the five-dit field. -/

open Matrix FTQCLean FTQCLean.AharonovBenOr.TwoBlockSumBoundary
open FTQCLean.AddressedFaultSupport FTQCLean.AharonovBenOr.FeedbackGate

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def mixed : QuditPauli 5 (Wire (Fin 2)) :=
  ⟨fun s => if s = (none, 0) then 1 else 0,
    fun s => if s = (some (), 0) then 2 else 0, 0⟩

/-- Target X gains control X, while control Z loses target Z. The
nonbinary field makes an incorrect plus sign observable. -/
example : (propagate [0, 1] mixed).x (some (), 0) = 1 ∧
    (propagate [0, 1] mixed).z (none, 0) = 3 := by
  decide +kernel

/-- The fault never reaches a different coordinate simply because
that gate is executed later on the same pair of logical blocks. -/
example : (propagate [0, 1] mixed).x (some (), 1) = 0 ∧
    (propagate [0, 1] mixed).z (none, 1) = 0 := by
  decide +kernel

/-- A second visit doubles the signed change; only complete, nodup
orders may be identified with the single encoded SUM. -/
example : (propagate [0, 0, 1] mixed).x (some (), 0) = 2 ∧
    (propagate [0, 0, 1] mixed).z (none, 0) = 1 := by
  decide +kernel

private def removedFirst : History ([0, 1] : List (Fin 2)) 5 where
  steps := [.replaced (addressed (coordinateGate 0)) 1 (one_mem _),
    .ideal (addressed (coordinateGate 1))]
  schedule_eq := rfl

/-- A joint faulty location has two ports but one fault column. -/
example : removedFirst.faultColumns = {0} := by
  decide +kernel
