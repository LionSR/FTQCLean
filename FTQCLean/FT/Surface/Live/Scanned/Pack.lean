/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Slot

/-!
# Packing all physical events in the previous space-time budget

The merged circuit uses the twenty-one beats reserved for its own
effective sites. A surviving port location in the original alphabet
has a non-merge target, so the two allocations cannot collide.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Relay.Ledger

namespace Wiring

variable {Ω A B : Type} {K : ℕ}

open Memory.Extraction (Beat)

abbrev Wide (K : ℕ) (A B : Type) :=
  ((A × (Layout.Instruction (K + 1) × Beat)) ⊕ B × LeafEvent K) ⊕
    Bell.Endpoint (Index K A B) (K + 1)

noncomputable def wideOld : Old K A B ↪ Wide K A B where
  toFun := Sum.map (Sum.map (Prod.map id (Port.table (K + 1)).place) id) id
  inj' := ((Function.injective_id.prodMap (Port.table _).place.injective).sumMap
    Function.injective_id).sumMap Function.injective_id

def wideEvent : Event K ↪ Layout.Instruction (K + 1) × Beat where
  toFun := Prod.map target id ∘ (Merged.table (K + 1) (K + 1)).place
  inj' := (target.injective.prodMap Function.injective_id).comp
    (Merged.table _ _).place.injective

def wideNew : A × Event K ↪ Wide K A B where
  toFun x := .inl (.inl (x.1, wideEvent x.2))
  inj' := by
    rintro ⟨a, e⟩ ⟨b, f⟩ h
    obtain ⟨rfl, eq⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h))
    exact congrArg (Prod.mk _) (wideEvent.injective eq)

theorem apart {x : Old K A B} (u : Used (Sum.inl x)) (y : A × Event K) :
    wideOld x ≠ wideNew y := by
  intro eq
  rcases x with (⟨a, o|o⟩|b)|t
  · exact u a o rfl
  · have h := congrArg Prod.fst (Prod.mk.inj (Sum.inl.inj (Sum.inl.inj eq))).2
    contradiction
  · have h := Sum.inl.inj eq
    contradiction
  · contradiction

noncomputable def pack : Slot K A B ↪ Wide K A B where
  toFun v := Sum.elim wideOld wideNew v.val
  inj' := by
    rintro ⟨x|x, hx⟩ ⟨y|y, hy⟩ h
    · exact Subtype.ext (congrArg Sum.inl (wideOld.injective h))
    · exact (apart hx y h).elim
    · exact (apart hy x h.symm).elim
    · exact Subtype.ext (congrArg Sum.inr (wideNew.injective h))

end Wiring

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
