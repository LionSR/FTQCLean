/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Drives

/-!
# Addressed preparation at every endpoint

The disjoint sum separates preparations from local operations and
seed production. Neither the data bit nor an adaptive branch can
alter the support label assigned to an occurrence.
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

def address {A B : Type} : Event K A B ↪ Route.Space K A B := Layout.right _ _

noncomputable def supply (ω : Ω) (j : Basis.Slot K r n k) (e : (Job.circuit j).Event) :=
  if address ⟨j, e⟩ ∈ path ω then L ω (address ⟨j, e⟩) else 0

theorem connected (ω : Ω) (j : Basis.Slot K r n k) :
    supply path L ω j = signal (Lots.sub Job.circuit (Route.fresh path) j)
      (Lots.marks Job.circuit (Route.freshMarks (fuse L)) j) ω := by
  funext e
  simp only [supply, signal, Lots.sub, Route.fresh, Relay.Ledger.mem_restrict]
  exact if_congr Iff.rfl rfl rfl

theorem driven (ω : Ω) (j : Basis.Slot K r n k) :
    Drives (supply path L ω j) (Basis.source path (fuse L) x ω j) := by
  rw [connected]
  by_cases h : ∃ i, j = Basis.site i
  · obtain ⟨i, rfl⟩ := h
    exact .data (Basis.pulses path (fuse L) ω i) (Basis.value x i) _
      ((square (K + 1)).occurs _ _ ω)
  unfold Basis.source
  erw [Basis.original (D := fun t => Draw (Block (Job.Shape t))) _ _ j h]
  exact drive_job j (Lots.sub Job.circuit (Route.fresh path) j)
    (Lots.marks Job.circuit (Route.freshMarks (fuse L)) j) ω

theorem supplied (hk : 0 < k) (ω : Ω) (j : Basis.Slot K r n k) :
    Drives (supply path L ω j) (Basis.source path (fuse L) x ω j) ∧
    Builds (cost j) (Basis.source path (fuse L) x ω j) ∧
    beginAt hk j + cost j = due hk j ∧ due hk j ≤ depth K r k :=
  ⟨driven path L x ω j, ready path (fuse L) x hk ω j⟩

end Calendar

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
