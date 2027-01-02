/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Toric.SpacetimeWitness
/-! Run with `tools/lake.sh env lean tests/Toric/SpacetimeWitness.lean`. -/

open Toric Toric.Spacetime Finset
open scoped symmDiff

/- Two of the three edges of a noncontractible ring are miscorrected to the third.
The discrepancy saturates the spatial length bound, and its two halves have costs 6 and 3. -/
#guard
  let e (i : Fin 3) : Location 3 1 := .inl (0, .inl (i, 0))
  let F := {e 0, e 1}
  let S := insert (e 2) F
  logicalFailure (0, 0) 3 1 F &&
    (decode 3 1 (chainBoundary (ofSet F))).any fun c =>
      let C := F2.support (faultVector c)
      decide (S = F ∆ C ∧ chainBoundary (ofSet S) = 0) &&
        setCost 1 0 S == 3 && setCost 3 1 (S ∩ F) == 6 && setCost 3 1 (S ∩ C) == 3

/- Changing the relative costs switches the fitted history. The four-edge rectangular
discrepancy is closed and has zero projected winding. -/
#guard
  let F : Finset (Location 2 2) := {.inr (0, (0, 0)), .inr (0, (1, 0))}
  let d := chainBoundary (ofSet F)
  (decode 1 3 d).any (fun c =>
    let C := F2.support (faultVector c)
    let S := F ∆ C
    decide (C.card = 2 ∧ c.readout = 0) &&
      decide (chainBoundary (ofSet S) = 0 ∧ winding (0, 0) (project (ofSet S)) = 0) &&
      setCost 1 3 S == 8 && setCost 1 3 (S ∩ C) == 2 && setCost 1 3 (S ∩ F) == 6) &&
    (decode 3 1 d).any fun c => decide (F2.support (faultVector c) = F)

/-- Lift the third edge of a spatial ring into the next layer and join its endpoints in time. -/
private def detour : Finset (Location 3 2) :=
  {.inl (0, .inl (0, 0)), .inl (0, .inl (1, 0)), .inl (1, .inl (2, 0)),
   .inr (0, (1, 0)), .inr (0, (2, 0))}

/- Independently enumerate the 32 restricted paths at odds-matched unequal rates.
The normalized product bound is rational: 8/17 for each spatial edge, 4/5 for each temporal one. -/
#guard
  let rate : Location 3 2 → ℚ := Sum.elim (fun _ => 1 / 17) (fun _ => 1 / 5)
  let mass (F : Finset (Location 3 2)) := (∏ i ∈ F, rate i) * ∏ i ∈ detour \ F, (1 - rate i)
  let event := detour.powerset.filter fun F => setCost 2 1 detour ≤ 2 * setCost 2 1 (detour ∩ F)
  let prob := ∑ F ∈ event, mass F
  decide (chainBoundary (ofSet detour) = 0 ∧ winding (0, 0) (project (ofSet detour)) = (1, 0)) &&
    setCost 1 0 detour == 3 && setCost 2 1 detour == 8 &&
    event.card == 19 && (∑ F ∈ detour.powerset, mass F) == 1 && prob == 1993 / 122825 &&
    decide (prob ≤ (8 / 17) ^ 3 * (4 / 5) ^ 2)
