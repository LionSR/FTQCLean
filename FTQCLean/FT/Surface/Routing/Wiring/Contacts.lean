/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Links
import FTQCLean.FT.Surface.Routing.Operations.Entry

/-!
# Simultaneous handoffs across a physical patch boundary

A contact consumes one delivered patch at the next layer. Its
coordinate renaming can include the folded transpose. Disjoint
producers and destinations give disjoint physical operands even if
some preparation pulses are two-qubit gates.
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

variable {I J : Type}

def inlet (z : Port K r n k × Bool) (surgery : Bool) (q : Q K) : Leg K r n k :=
  (.inl (z.1, newInput surgery (side z.2 q)), false)

theorem inlet_unique {x y : Port K r n k × Bool} {b c : Bool} {q v : Q K}
    (h : inlet x b q = inlet y c v) : x = y ∧ q = v := by
  obtain ⟨hx, he⟩ := Prod.mk.inj (Sum.inl.inj (Prod.mk.inj h).1)
  obtain ⟨hb, hq⟩ := side_unique (new_unique he).2
  exact ⟨Prod.ext hx hb, hq⟩

theorem inlet_time (x : Port K r n k × Bool) (b : Bool) (q : Q K) :
    instant (inlet x b q) = Epoch.begins x.1 := by
  rw [instant, inlet]
  change Epoch.time (.inl (x.1, newInput b (side x.2 q))) = _
  rw [Epoch.port_time, new_time, add_zero]

structure Contacts (K r n k : ℕ) (I : Type) where
  fromPatch : I ↪ Product K r n k
  toPatch : I ↪ Port K r n k × Bool
  surgery : I → Bool
  rename : I → Equiv.Perm (Q K)
  delivered : ∀ i, ready (fromPatch i) = Epoch.begins (toPatch i).1

namespace Contacts

variable (C : Contacts K r n k I)

noncomputable def wires : Links K r n k (I × Q K) where
  left := {
    toFun := fun u => emit (C.fromPatch u.1) u.2
    inj' := by
      intro a b e
      exact Prod.ext (C.fromPatch.injective (emit_unique e).1) (emit_unique e).2 }
  right := {
    toFun := fun u => inlet (C.toPatch u.1) (C.surgery u.1) (C.rename u.1 u.2)
    inj' := by
      rintro ⟨i, q⟩ ⟨j, p⟩ h
      obtain ⟨e, g⟩ := inlet_unique h
      obtain rfl : i = j := C.toPatch.injective e
      exact Prod.ext rfl ((C.rename i).injective g) }
  adjacent := by
    rintro ⟨i, q⟩
    exact (inlet_time _ _ _).trans ((C.delivered i).symm.trans (out_time _ _).symm)

theorem apart (D : Contacts K r n k J) (s : ∀ i j, C.fromPatch i ≠ D.fromPatch j)
    (t : ∀ i j, C.toPatch i ≠ D.toPatch j) : C.wires.Compatible D.wires :=
  ⟨fun i j h => s i.1 j.1 (emit_unique h).1, fun i j h => t i.1 j.1 (inlet_unique h).1⟩

end Contacts

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
