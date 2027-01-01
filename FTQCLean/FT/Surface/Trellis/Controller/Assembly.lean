/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Controller.Network
import FTQCLean.FT.Surface.Trellis.Controller.Law

/-!
# Supplying the entire adaptive circuit with the new readers

Allocate one independent pair per reservation, including unselected
alternatives. A single network works for all draws, all private tapes,
all programs and all output types. Each physical branch weight and
the supplied quantum state agree separately before averaging.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

open Timed.Calendar (supply)
open Timed.SpaceTime.Epoch (beginAt due)

variable {K r n k : ℕ} {Ω : Type}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : Logical.Bits n) (C : Network path L x)

structure Running : Prop where
  fixed : ∀ j, Linked (fun a => (Timed.Calendar.jobTime j a).val)
    (fun ψ => supply path L ψ j) (fun ψ => source path (Timed.fuse L) x ψ j) (C j)
  storage : ∀ j,
    Fintype.card (C j).controller.State ≤ 2 ^ Trellis.allot (Fintype.card (Job.Shape j))
  deadline : ∀ j : Basis.Slot K r n k,
    beginAt j + (Fintype.card (Job.Shape j) + 1) * 21 < due j ∧ due j ≤ Timed.depth K r k

theorem running : ∃ C, Running path L x C := by
  choose D h using at_slot path L x
  refine ⟨D, h, fun j => (h j).capacity, ?_⟩
  intro j
  obtain ⟨eq, le⟩ := Timed.SpaceTime.Epoch.ready j
  unfold Timed.Calendar.cost Timed.scan at eq
  exact ⟨by omega, le⟩

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
