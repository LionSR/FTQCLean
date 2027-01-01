/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Network

/-!
# Attaching one scheduled computation to a network

Inputs can come from the new region or from unused outputs of
the earlier network. No destination may already have been driven.
A path released after the last input contact stays available.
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

variable {I : Type} {G : Network K r n k} {R : Region K r n k}
    {C : Contacts K r n k I}

def Accepts (G : Network K r n k) (R : Region K r n k) (z : Product K r n k) :=
  placeOf z ∈ R ∨ G.free z

structure Extension (G : Network K r n k) (R : Region K r n k)
    (C : Contacts K r n k I) : Prop where
  fresh : Disjoint G.region R
  send : ∀ i, Accepts G R (C.fromPatch i)
  into : ∀ i, Sum.inl (C.toPatch i).1 ∈ R
  uniform : ∀ i j, (C.toPatch i).1 = (C.toPatch j).1 → C.surgery i = C.surgery j

namespace Extension

theorem unused (h : Extension G R C) {z : Product K r n k} (q : Accepts G R z)
    (x : Cable K r n k) (hx : x ∈ G.board) : x.src ≠ z := by
  intro e
  rcases q with a|a
  · exact Set.disjoint_left.mp h.fresh (G.inputs _ hx) (e.symm ▸ a)
  exact a.2 _ hx e

theorem separate (h : Extension G R C) : Apart G.board C.board := by
  rintro x hx _ ⟨i, rfl⟩
  refine ⟨h.unused (h.send i) x hx, ?_⟩
  intro e
  have p := G.outputs _ hx
  rw [e] at p
  exact Set.disjoint_left.mp h.fresh p (h.into i)

def join (h : Extension G R C) : Network K r n k where
  region := G.region ∪ R
  board := G.board ∪ C.board
  safe := G.safe.union C.safe h.separate
  inputs := by
    rintro x (hx|⟨i, rfl⟩)
    · exact Or.inl (G.inputs x hx)
    exact (h.send i).elim Or.inr (fun t => Or.inl t.1)
  outputs := by
    rintro x (hx|⟨i, rfl⟩)
    · exact Or.inl (G.outputs x hx)
    exact Or.inr (h.into i)
  uniform := by
    have apart (x : Cable K r n k) (hx : x ∈ G.board) (i : I) :
        x.dst.1 ≠ (C.toPatch i).1 := fun e =>
      Set.disjoint_left.mp h.fresh (G.outputs x hx) (e.symm ▸ h.into i)
    rintro x (hx|⟨i, rfl⟩) y (hy|⟨j, rfl⟩) eq
    · exact G.uniform x hx y hy eq
    · exact (apart x hx j eq).elim
    · exact (apart y hy i eq.symm).elim
    exact h.uniform i j eq

theorem release (h : Extension G R C) {z : Product K r n k} (a : Accepts G R z)
    (after : ∀ i, ready (C.fromPatch i) < ready z) : h.join.free z := by
  refine ⟨a.elim Or.inr (fun p => Or.inl p.1), ?_⟩
  rintro x (hx|⟨i, rfl⟩)
  · exact h.unused a x hx
  exact fun e => (ne_of_lt (after i)) (congrArg ready e)

end Extension

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
