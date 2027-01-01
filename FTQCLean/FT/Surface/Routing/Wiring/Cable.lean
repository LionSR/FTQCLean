/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Pipeline

/-!
# A set of patch connections for a complete branch

There is a separate uniqueness condition on the producer and
consumer. In particular, the same factory packet cannot be used
twice. A set can contain all three retries without conditioning
on which one the controller will choose.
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

variable {I : Type}

structure Cable (K r n k : ℕ) where
  src : Product K r n k
  dst : Port K r n k × Bool
  surgery : Bool
  rename : Equiv.Perm (Q K)
  time : ready src = Epoch.begins dst.1

abbrev Board (K r n k : ℕ) := Set (Cable K r n k)

def Contacts.contact (C : Contacts K r n k I) (i : I) : Cable K r n k :=
  ⟨C.fromPatch i, C.toPatch i, C.surgery i, C.rename i, C.delivered i⟩

def Contacts.board (C : Contacts K r n k I) := Set.range C.contact

structure Safe (S : Board K r n k) : Prop where
  src : S.InjOn Cable.src
  dst : S.InjOn Cable.dst

theorem Contacts.safe (C : Contacts K r n k I) : Safe C.board := by
  constructor
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ e
    exact congrArg C.contact (C.fromPatch.injective e)
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ e
  exact congrArg C.contact (C.toPatch.injective e)

def Safe.all {S : Board K r n k} (h : Safe S) : Contacts K r n k S where
  fromPatch := ⟨fun x => x.val.src,
    fun a b e => Subtype.ext (h.src a.property b.property e)⟩
  toPatch := ⟨fun x => x.val.dst,
    fun a b e => Subtype.ext (h.dst a.property b.property e)⟩
  surgery x := x.val.surgery
  rename x := x.val.rename
  delivered x := x.val.time

def Apart (A B : Board K r n k) :=
  ∀ a ∈ A, ∀ b ∈ B, a.src ≠ b.src ∧ a.dst ≠ b.dst

theorem Safe.union {A B : Board K r n k} (ha : Safe A) (hb : Safe B)
    (d : Apart A B) : Safe (A ∪ B) := by
  constructor
  · rintro a (h|h) b (g|g) eq
    · exact ha.src h g eq
    · exact ((d a h b g).1 eq).elim
    · exact ((d b g a h).1 eq.symm).elim
    exact hb.src h g eq
  rintro a (h|h) b (g|g) eq
  · exact ha.dst h g eq
  · exact ((d a h b g).2 eq).elim
  · exact ((d b g a h).2 eq.symm).elim
  exact hb.dst h g eq

theorem Safe.parallel {D : I → Board K r n k} (h : ∀ i, Safe (D i))
    (d : Pairwise (fun i j => Apart (D i) (D j))) : Safe (⋃ i, D i) := by
  constructor
  · intro a ha b hb eq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
    have e : i = j := Classical.byContradiction fun ne => (d ne a hi b hj).1 eq
    subst j
    exact (h i).src hi hj eq
  intro a ha b hb eq
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
  have e : i = j := Classical.byContradiction fun ne => (d ne a hi b hj).2 eq
  subst j
  exact (h i).dst hi hj eq

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
