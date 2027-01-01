/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Routes

/-!
# Original circuit locations and comparison origins

The physical alphabet is the disjoint sum of the existing native
locations and the stabilizer preparation circuits. The two former
Bell preparation slots are now noisy waits on the prepared inputs.
Only the proof of fault tolerance introduces extra frame origins.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Scanned.Wiring (All Used)
open Bell (Pulse Endpoint)

namespace Route

variable {K : ℕ} {A B Ω : Type}

def core : A ↪ Channel A := ⟨fun a => (a, none), fun _ _ h => (Prod.mk.inj h).1⟩

def widen : All K A B ↪ Address K A B where
  toFun := Sum.map
    (Sum.map (Sum.map (Prod.map core id) id) (Prod.map (Prod.map (Sum.map core id) id) id))
    (Prod.map core id)
  inj' :=
    let i := @Function.injective_id
    ((core.injective.prodMap i).sumMap i |>.sumMap
      (((core.injective.sumMap i).prodMap i).prodMap i)).sumMap (core.injective.prodMap i)

abbrev Existing := Scanned.Wiring.Slot

def keep : Existing K A B ↪ Address K A B := Scanned.Wiring.forget.trans widen

theorem keep_used (x : Existing K A B) : Used (keep x) := by
  intro a o eq
  rcases x with ⟨((⟨b, e⟩|y)|z)|w, hx⟩
  · have h : (core b, e) = (a, Scanned.Wiring.oldSlot o) :=
      Sum.inl.inj (Sum.inl.inj (Sum.inl.inj eq))
    exact hx b o (by rw [(Prod.mk.inj h).2]; rfl)
  · exact Sum.inr_ne_inl (Sum.inl.inj (Sum.inl.inj eq))
  · exact Sum.inr_ne_inl (Sum.inl.inj eq)
  exact Sum.inr_ne_inl eq

def aux (a : A) (z : Extra) : LineIndex K A B := .inl (a, some z)

theorem separate (x : Existing K A B) (a : A) (z : Extra) (u : Patches (K + 1)) (t : Pulse) :
    keep x ≠ cell ((aux a z, u), t) := by
  intro eq
  rcases x with ⟨(v|⟨⟨b|b, q⟩, s⟩)|w, _⟩
  · exact Sum.inl_ne_inr (Sum.inl.inj eq)
  · have h : core b = (a, some z) := Sum.inl.inj
      (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj eq))).1).1
    exact (by simp : (none : Option Extra) ≠ some z) (Prod.mk.inj h).2
  · exact Sum.inr_ne_inl (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj (Sum.inl.inj eq))).1).1
  exact Sum.inr_ne_inl eq

abbrev Space (K : ℕ) (A B : Type) := Existing K A B ⊕ Prepared.Event K A B

noncomputable instance eqSpace (K : ℕ) (A B : Type) : DecidableEq (Space K A B) :=
  Classical.decEq _

noncomputable instance finiteSpace (K : ℕ) (A B : Type) [Fintype A] [Fintype B] :
    Fintype (Space K A B) := by
  letI : Fintype (Existing K A B) := Scanned.Wiring.slotFinite _ _ _
  letI : Fintype (Prepared.Event K A B) := inferInstance
  unfold Space
  infer_instance

variable [Fintype A] [Fintype B] (path : Ω → Finset (Space K A B)) (L : Ω → Space K A B → Stamp)

noncomputable def direct := Relay.Ledger.restrict (Layout.left _ _) path
noncomputable def fresh := Relay.Ledger.restrict (Layout.right _ _) path

def directMarks (ω : Ω) := L ω ∘ Sum.inl
def freshMarks (ω : Ω) := L ω ∘ Sum.inr

noncomputable def base (ω : Ω) := (direct path ω).map keep

noncomputable def baseLabels (ω : Ω) : Address K A B → Stamp :=
  Function.extend keep (directMarks L ω) 0

omit [Fintype A] [Fintype B] in
theorem saved (ω : Ω) (x : Existing K A B) :
    baseLabels L ω (keep x) = L ω (.inl x) := keep.injective.extend_apply _ _ _

theorem no_aux (ω : Ω) (a : A) (z : Extra) (u : Patches (K + 1)) (t : Pulse) :
    cell ((aux a z, u), t) ∉ base path ω := by
  intro h
  obtain ⟨x, _, eq⟩ := mem_map.mp h
  exact separate x _ _ _ _ eq

end Route

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
