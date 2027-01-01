/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Cable

/-!
# Disjoint physical regions and unconsumed outputs

A region consists of extraction lines and factory leaves. A
candidate can pass a child on to the next region only while its
output is available. This accounts for the selected physical
output even on the failure branch.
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

abbrev Region (K r n k : ℕ) := Set (Port K r n k ⊕ Seeds r k)

def placeOf : Product K r n k → Port K r n k ⊕ Seeds r k
  | .inl (a, _) | .inr (.inl (a, _)) => .inl a
  | .inr (.inr b) => .inr b

structure Network (K r n k : ℕ) where
  region : Region K r n k
  board : Board K r n k
  safe : Safe board
  inputs : ∀ x ∈ board, placeOf x.src ∈ region
  outputs : ∀ x ∈ board, Sum.inl x.dst.1 ∈ region
  uniform : ∀ x ∈ board, ∀ y ∈ board, x.dst.1 = y.dst.1 → x.surgery = y.surgery

namespace Network

variable {I : Type} {G H : Network K r n k} {z : Product K r n k}

def free (G : Network K r n k) (z : Product K r n k) :=
  placeOf z ∈ G.region ∧ ∀ x ∈ G.board, x.src ≠ z

def blank (R : Region K r n k) : Network K r n k where
  region := R
  board := ∅
  safe := ⟨Set.injOn_empty _, Set.injOn_empty _⟩
  inputs _ h := False.elim h
  outputs _ h := False.elim h
  uniform _ h := False.elim h

theorem apart (h : Disjoint G.region H.region) : Apart G.board H.board := by
  intro a ha b hb
  constructor
  · intro e
    exact Set.disjoint_left.mp h (G.inputs _ ha) (e.symm ▸ H.inputs _ hb)
  intro e
  exact Set.disjoint_left.mp h (G.outputs _ ha) (e.symm ▸ H.outputs _ hb)

def gather (D : I → Network K r n k)
    (h : Pairwise fun i j => Disjoint (D i).region (D j).region) : Network K r n k where
  region := ⋃ i, (D i).region
  board := ⋃ i, (D i).board
  safe := Safe.parallel (fun i => (D i).safe) fun {_ _} ne => apart (h ne)
  inputs := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, (D i).inputs _ hi⟩
  outputs := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, (D i).outputs _ hi⟩
  uniform := by
    intro x hx y hy eq
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
    have a : i = j := by
      by_contra ne
      exact Set.disjoint_left.mp (h ne) ((D i).outputs _ hi) (eq.symm ▸ (D j).outputs _ hj)
    subst j
    exact (D i).uniform x hi y hj eq

theorem available {D : I → Network K r n k}
    (h : Pairwise fun i j => Disjoint (D i).region (D j).region) {i : I}
    (e : (D i).free z) : (gather D h).free z := by
  refine ⟨Set.mem_iUnion.mpr ⟨i, e.1⟩, ?_⟩
  intro x hx eq
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
  by_cases a : j = i
  · subst j
    exact e.2 x hj eq
  exact Set.disjoint_left.mp (h a) ((D j).inputs x hj) (eq.symm ▸ e.1)

end Network

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
