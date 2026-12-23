/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.OccurrenceMaskRecovery
/-! Exact probability regressions for shared and multiport physical footprints. -/

open FTQCLean.AharonovBenOr FTQCLean.AharonovBenOr.RecoveryFaultSets

namespace AharonovBenOrOccurrenceMaskRecoveryTest

private def half (_ : Fin 3) : ℚ := 1 / 2

private def sharedLane (i : Fin 3) : RecoveryMasks (Fin 2) :=
  if i = 2 then ⟨∅, ∅, ∅, {1}⟩ else ⟨{0}, ∅, ∅, ∅⟩

private def twoPort (i : Fin 3) : RecoveryMasks (Fin 2) :=
  if i = 2 then ⟨∅, {0}, ∅, {1}⟩ else ⟨{0}, ∅, ∅, ∅⟩

-- Two different physical faults on the same lane can both be tolerated.
example : RecoveryMasks.fitsMass half sharedLane Finset.univ RecoveryMasks.empty
    ∅ ∅ 1 1 = 5 / 8 := by decide +kernel

-- A single fault acting on two different lanes exceeds this radius.
example : RecoveryMasks.fitsMass half twoPort Finset.univ RecoveryMasks.empty
    ∅ ∅ 1 1 = 1 / 2 := by decide +kernel

-- Incoming phase error prevents both early-location faults, but not the last tail.
example : RecoveryMasks.fitsMass half sharedLane Finset.univ RecoveryMasks.empty
    ∅ {1} 1 1 = 1 / 4 := by decide +kernel

-- To keep the union inside lane one, locations zero and one must both be clean.
example : OccurrenceMass.expect half Finset.univ
    (fun s => if s.biUnion (fun i => (sharedLane i).terminal) ⊆ ({1} : Finset (Fin 2))
      then 1 else 0) = 1 / 4 := by decide +kernel

-- Reordering distinct physical locations leaves the computation unchanged.
example : RecoveryMasks.evaluate half sharedLane ∅ ∅ 1 1 [2, 0, 1] RecoveryMasks.empty =
    5 / 8 := by decide +kernel

-- A failing initial mask rejects even before a remaining location is sampled.
example : RecoveryMasks.evaluate half sharedLane ∅ ∅ 1 1 [0, 1] (twoPort 2) = 0 := by decide +kernel

end AharonovBenOrOccurrenceMaskRecoveryTest
