/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Merged.Routing

/-!
# A common physical path for live factories and merged scans

A port may run memory, readout or either orientation of surgery.
Its new scan addresses are disjoint from the rest of the network.
The comparison path adds only the fixed image of the affected
merged sites. The addresses of the original projective model will
be omitted from the physical alphabet.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
namespace Wiring

abbrev Event (K : ℕ) := Merged.Location (K + 1) (K + 1)
abbrev Node (K : ℕ) := Merged.Nodes (K + 1) (K + 1)
abbrev Op (K : ℕ) := Operation (K + 1) (K + 1)
abbrev Old (K : ℕ) (A B : Type) := Relay.Ledger.Space K A B
abbrev All (K : ℕ) (A B : Type) := Old K A B ⊕ A × Event K
abbrev Marks (Ω : Type) (K : ℕ) (A B : Type) := Ω → All K A B → Stamp

noncomputable instance eqAll (K : ℕ) (A B : Type) : DecidableEq (All K A B) := Classical.decEq _

variable {Ω A B : Type} {K : ℕ}

def oldSlot : Op K ↪ PortEvent (K + 1) where
  toFun o := Sum.inl o
  inj' := fun _ _ h => Sum.inl.inj h

def oldLink (a : A) : Op K ↪ Old K A B where
  toFun o := .inl (.inl (a, oldSlot o))
  inj' := fun _ _ h => oldSlot.injective (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h))).2

def fresh (a : A) : Event K ↪ All K A B := (Layout.fix a).trans (Layout.right _ _)

variable (path : Ω → Finset (All K A B)) (L : Marks Ω K A B)

noncomputable def sub (a : A) := Relay.Ledger.restrict (fresh a) path

def bits (a : A) (ω : Ω) := L ω ∘ fresh a

noncomputable def circuit (ω : Ω) (a : A) := Merged.draw (sub path a) (bits L a) ω

theorem occurs (ω : Ω) (a : A) (e : Event K) :
    let p := (Merged.table (K + 1) (K + 1)).place e
    circuit path L ω a p.1 p.2 = if fresh a e ∈ path ω then L ω (fresh a e) else 0 := by
  simp only [circuit, Merged.at_location, sub, Relay.Ledger.mem_restrict, bits,
    Function.comp_apply]

noncomputable def labels : Relay.Ledger.Labels Ω K A B where
  mark ω x := L ω (.inl x)
  merge ω a := Merged.history (circuit path L ω a)

def original (ω : Ω) := (path ω).toLeft

noncomputable def touched (ω : Ω) (a : A) : Finset (Op K) :=
  ((Merged.contacts (K + 1) (K + 1)).reached (sub path a) ω).map Merged.address

variable [Fintype A]

noncomputable def reduced (ω : Ω) : Finset (Old K A B) :=
  original path ω ∪ univ.biUnion fun a => (touched path ω a).map (oldLink a)

theorem on_path (ω : Ω) (a : A) (o : Op K) (h : o ∈ touched path ω a) :
    oldLink a o ∈ reduced path ω :=
  mem_union_right _ (mem_biUnion.mpr ⟨a, mem_univ _, mem_map_of_mem _ h⟩)

theorem classify (ω : Ω) (x : Old K A B) (h : x ∈ reduced path ω) :
    Sum.inl x ∈ path ω ∨ ∃ a o, o ∈ touched path ω a ∧ x = oldLink a o := by
  rcases mem_union.mp h with hx|hx
  · exact .inl (mem_toLeft.mp hx)
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hx
  obtain ⟨o, ho, rfl⟩ := mem_map.mp ha
  exact .inr ⟨a, o, ho, rfl⟩

end Wiring

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
