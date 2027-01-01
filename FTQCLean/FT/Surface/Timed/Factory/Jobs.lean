/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Clock.Supply

/-!
# The actual preparation distribution is available at each deadline

Each product supply is started at its deadline minus its own
duration. The input address selects the bit preparation channel.
Every other address executes its original recipe on that same draw.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Relay (Packet PortIndex RowIndex Roots Seeds RegisterKet)
open Route (origins history comparison)
open Sweep.Latency (steps selectSite)
open Initialization (Block Square)

variable {K r n k : ℕ}
variable {Ω : Type} (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : Logical.Bits n)

namespace Calendar

variable (hk : 0 < k)

noncomputable def beginAt (j : Basis.Slot K r n k) := due hk j - cost j

theorem just_in_time (j : Basis.Slot K r n k) : beginAt hk j + cost j = due hk j :=
  Nat.sub_add_cancel ((cost_bound j).trans (in_time hk j).1)

theorem built (ω : Ω) (j : Basis.Slot K r n k) :
    Builds (cost j) (Basis.source path L x ω j) := by
  by_cases h : ∃ i, j = Basis.site i
  · obtain ⟨i, rfl⟩ := h
    rw [cost, show extra (Basis.site i) = 0 from rfl, add_zero]
    exact .data (Basis.pulses path L ω i) (Basis.value x i)
  unfold Basis.source
  erw [Basis.original (D := fun t => Draw (Block (Job.Shape t))) _ _ j h]
  exact block j (Lots.sub Job.circuit (Route.fresh path) j)
    (Lots.marks Job.circuit (Route.freshMarks L) j) ω

theorem ready (ω : Ω) (j : Basis.Slot K r n k) :
    Builds (cost j) (Basis.source path L x ω j) ∧
    beginAt hk j + cost j = due hk j ∧ due hk j ≤ depth K r k :=
  ⟨built path L x ω j, just_in_time hk j, (in_time hk j).2⟩

end Calendar

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
