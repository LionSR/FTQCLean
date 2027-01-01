/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Batch
import FTQCLean.FT.Surface.Routing.Resources.Face

/-!
# The incoming and outgoing patch ports of a simultaneous step

A bank receives one patch per operand. The feedback on a
surviving patch is used immediately. A destructive read removes
the measured patch, so its outgoing port is supplied by a reset
or by the packet arriving at that boundary.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

namespace PatchWire

open Calendar (Key)

variable {p w t : ℕ}

structure Rack (K r n k w t : ℕ) where
  port : Fin (w + 2) ↪ Port K r n k
  begins : ∀ i, Epoch.begins (port i) = t
  packet : Product K r n k
  packetLabel : Equiv.Perm (Q K)
  release : ready packet = t + span (K + 1)
  fresh : ∀ i b, packet ≠ .inl (port i, b)

namespace Rack

variable (R : Rack K r n k w t) (size : p = (w + 1) * 2) (a : Step p)

def pairs : Fin p ↪ Port K r n k × Bool :=
  (plan size a).symm.toEmbedding.trans (((line w a).trans R.port).prodMap (.refl _))

def inputs : Intake K r n k p t where
  dest := R.pairs size a
  mode i := surgery a ((plan size a).symm i).1
  label i := incoming K a ((plan size a).symm i)
  start _ := R.begins _

def prepared (b : Kind) : Product K r n k :=
  .inr (.inl (R.port 0, .inr (.inl b)))

def install : Target → Product K r n k
  | .zero => R.prepared (.basis false)
  | .plus => R.prepared (.basis true)
  | .y => R.prepared .y
  | .t => R.packet

theorem available (b : Target) : ready (R.install b) = t + span (K + 1) := by
  have e (x : Kind) : ready (R.prepared x) = t + span (K + 1) :=
    (Epoch.reset (R.port 0) x).trans (congrArg (· + span (K + 1)) (R.begins 0))
  cases b
  · exact e _
  · exact e _
  · exact e _
  · exact R.release

theorem outside (i : Fin p) (b : Target) :
    R.install b ≠ .inl (R.pairs size a i) := by
  have e (x : Kind) : R.prepared x ≠ .inl (R.pairs size a i) := Sum.inr_ne_inl
  cases b
  · exact e _
  · exact e _
  · exact e _
  · exact R.fresh _ _

def deliver (i : Fin p) : Product K r n k :=
  match reload a i with
  | none => .inl (R.pairs size a i)
  | some b => R.install b

theorem distinct : Function.Injective (R.deliver size a) := by
  intro i j e
  rw [deliver, deliver] at e
  split at e <;> split at e
  · exact (R.pairs size a).injective (Sum.inl.inj e)
  · exact (R.outside size a _ _ e.symm).elim
  · exact (R.outside size a _ _ e).elim
  apply only_one (a := a) <;> assumption

def rename (i : Fin p) : Equiv.Perm (Q K) :=
  match reload a i with
  | some .t => R.packetLabel
  | _ => outgoing K a ((plan size a).symm i)

def outputs : Offer K r n k p (t + span (K + 1)) where
  source := ⟨R.deliver size a, R.distinct size a⟩
  label := R.rename size a
  done := by
    intro i
    change ready (R.deliver size a i) = _
    rw [deliver]
    split
    · exact congrArg (· + span (K + 1)) (R.inputs size a |>.start i)
    exact R.available _

end Rack

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
