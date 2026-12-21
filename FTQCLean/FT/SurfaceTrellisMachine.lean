/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceTrellisAssembly
import FTQCLean.FT.SurfaceTrellisStore

/-!
# Reading each pulse out of a shared classical bank

The packings, controller maps and readout addresses are static.
For each branch the shared bank supplies the noisy last pulse of
each job from its current cell, before the end of its reservation.
Both the branch weight and the state are recovered simultaneously.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

open Timed.SpaceTime.Epoch (beginAt due)

variable {K r n k : ℕ} {Ω : Type}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : Logical.Bits n)

abbrev readers (C : Network path L x) : MemoryBank.Readers K r n k := fun j => (C j).controller

structure Machine where
  net : Network path L x
  online : Running path L x net
  codes : MemoryBank.Packing (readers path L x net)

noncomputable def install : Machine path L x :=
  let h := (running path L x).choose_spec
  ⟨_, h, Classical.choice (MemoryBank.packs _ h.storage)⟩

namespace Machine

variable {path L x} (A : Machine path L x)
    (ω : Ω) (u : (sample path (Timed.fuse L) x ω).Tape)

noncomputable def signals : MemoryBank.Reports K r n k :=
  fun j => (A.net j).report ω (u j)

noncomputable def store := MemoryBank.bank _ A.codes (A.signals ω u)

theorem causal (ψ : Ω) (v : (sample path (Timed.fuse L) x ψ).Tape) (t : ℕ)
    (h : MemoryBank.Past (A.signals ω u) (A.signals ψ v) t) :
    A.store ω u t = A.store ψ v t := MemoryBank.causal _ _ _ _ _ h

noncomputable def atPulse (j : Basis.Slot K r n k) :=
  beginAt j + (Fintype.card (Job.Shape j) + 1) * 21

noncomputable def control (j : Basis.Slot K r n k) :=
  (A.net j).controller.value
    (MemoryBank.unpack _ A.codes j (A.store ω u (atPulse j) (MemoryBank.tag j)))

noncomputable def packet (j : Basis.Slot K r n k) :=
  (A.net j).finish ω (u j) (A.control ω u j)

theorem correct (j : Basis.Slot K r n k) :
    A.packet ω u j = ((source path (Timed.fuse L) x ω j).weight (u j),
      (source path (Timed.fuse L) x ω j).value (u j)) := by
  refine Eq.trans ?_ ((A.online.fixed j).delivered ω (u j))
  unfold packet control store atPulse
  rw [MemoryBank.at_time _ _ _ _ _ (by positivity) (A.online.deadline j).1.le]
  exact congrArg ((A.net j).finish ω (u j))
    ((A.net j).controller.done (MemoryBank.clock j) (A.signals ω u j))

theorem on_time (j : Basis.Slot K r n k) :
    atPulse j < due j ∧ due j ≤ Timed.depth K r k :=
  (Timed.SpaceTime.Epoch.ready j).imp_left fun e => by
    unfold Timed.Calendar.cost Timed.scan at e
    unfold atPulse
    omega

noncomputable def emit : Stock K r n k := fun j => (A.packet ω u j).2

noncomputable def mass := ∏ j, (A.packet ω u j).1

theorem packets : A.emit ω u = (sample path (Timed.fuse L) x ω).value u :=
  funext fun j => congrArg Prod.snd (A.correct ω u j)

theorem weights : A.mass ω u = (sample path (Timed.fuse L) x ω).weight u :=
  prod_congr rfl fun j _ => congrArg Prod.fst (A.correct ω u j)

end Machine

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
