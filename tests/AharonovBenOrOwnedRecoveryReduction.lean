/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.OwnedRecoveryReduction

/-! Exact finite regressions for independent clocks using the same lanes. -/

open FTQCLean.AharonovBenOr.RecoveryFaultSets
open Finset

private def twoParents : OwnedRecovery (fun _ : Bool => Fin 3) (Bool × Fin 3) Bool where
  tag j := ⟨fun t => (j, t), fun _ _ h => congrArg Prod.snd h⟩
  separate h _ _ hpair := h (congrArg Prod.fst hpair)
  footprint _ t := ⟨{t == 2}, ∅, ∅, ∅⟩
  inputDit _ := ∅
  inputPhase _ := ∅
  radiusDit _ := 1
  radiusPhase _ := 1

/-- Two visits to one data lane are two occurrences but need not be
a bad pair. The minimal enumerator keeps only the two distinct-lane pairs. -/
example : twoParents.minimalBad false =
    ({{0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by
  decide +kernel

/-- The different owned clocks may both be bad on a single draw,
even though their physical data supports are identical. -/
example : twoParents.badParents {(false, 0), (false, 2), (true, 1), (true, 2)} = univ := by
  decide +kernel

/-- The same numerical local indexes belong to separate parents. A
location in one rectangle is not charged to the other. -/
example : twoParents.badParents {(false, 0), (false, 2)} = {false} := by
  decide +kernel

private def multiPort : OwnedRecovery (fun _ : Bool => Fin 3) (Bool × Fin 3) Bool :=
  { twoParents with footprint := fun _ t =>
      if t = 0 then ⟨{false, true}, ∅, ∅, ∅⟩ else twoParents.footprint false t }

/-- A single gate with two data ports can already break the
one-lane budget. One cannot read a quadratic bound off the radius. -/
example : multiPort.badParents {(false, 0)} = {false} := by
  decide +kernel

example : multiPort.witnesses false = ({{(false, 0)}, {(false, 1), (false, 2)}}) := by
  decide +kernel
