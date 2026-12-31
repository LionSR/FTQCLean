/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceWindowReach

/-!
# The marked read appears in the actual sampled stock

Every positive-weight history at the marked seed carries the test
through the deployed zero-state preparation. The final bit pulse
and all other jobs keep their usual physical weights.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Memory.Extraction (xStamp)
open Initialization.Patch (readAt)
open Initialization.Patch.Spike (fault second Handoff every_tape)
open Bell.LastPulse (weight)
open Route (marks)
open Timed.Calendar (Key idOf)

namespace Boundary

variable {K r n k : ℕ}

variable (a : Relay.RowIndex K r n k) (x : Logical.Bits n)

noncomputable def stock := sample (path a) (Timed.fuse marks) x true

def Seen (u : (stock a x).Tape) :=
  Handoff (square (K + 1)) (size K) (corner K) (K + 2) (u (Basis.site a))

theorem positive (hb : 4 ≤ K + 2) (u : (stock a x).Tape) (hu : 0 < (stock a x).weight u) :
    Seen a x u := by
  let D := source (path a) (Timed.fuse marks) x true
  have h : 0 < (D (Basis.site a)).weight (u (Basis.site a)) := by
    refine lt_of_le_of_ne ((D _).nonneg _) ?_
    intro e
    exact hu.ne (prod_eq_zero (mem_univ (Basis.site a)) e.symm).symm
  let r : Basis.Word (K + 1) := u (Basis.site a)
  change 0 < mass (prepare (Basis.pulses (path a) (Timed.fuse marks) true a) (Basis.value x a) r)
    at h
  rw [Buffered.weight, at_patch, ← Initialization.Patch.vector_weight _ _ (K + 2)] at h
  exact every_tape (square (K + 1)) (size K) (corner K) (K + 2) hb r h

open scoped Classical in
theorem full (hb : 4 ≤ K + 2) :
    ∑ u with Seen a x u, (stock a x).weight u = 1 := by
  rw [← (stock a x).total]
  refine sum_subset (filter_subset _ _) ?_
  intro u hu e
  exact le_antisymm (le_of_not_gt fun p =>
    e (mem_filter.mpr ⟨hu, positive a x hb u p⟩)) ((stock a x).nonneg _)

end Boundary

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
