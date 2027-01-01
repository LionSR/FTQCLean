/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Merged.Address

/-!
# Embedding a fixed influence relation in the complete reservation

An injective renaming of physical or decoder addresses leaves both
degree bounds unchanged. This will let us charge the merged scans in
one transfer, alongside memory and terminal pulses.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged

open Bell (Mask pa pa_apply pa_right)
open Noise (DataBits)

open Bell (Contact)

namespace Routing

variable {X Y V W : Type} {s f : ℕ}

def rename (A : Contact X Y s f) (i : X ↪ V) (j : Y ↪ W) : Contact V W s f where
  toRel v w := ∃ x y, v = i x ∧ w = j y ∧ A.toRel x y
  sources w := by
    by_cases h : ∃ y, w = j y
    · obtain ⟨y, rfl⟩ := h
      obtain ⟨S, hs, hit⟩ := A.sources y
      refine ⟨S.map i, by rwa [card_map], ?_⟩
      rintro _ ⟨x, z, rfl, eq, e⟩
      exact mem_map_of_mem i (hit x (j.injective eq ▸ e))
    · exact ⟨∅, by simp, fun _ ⟨_, y, _, e, _⟩ => (h ⟨y, e⟩).elim⟩
  targets v := by
    by_cases h : ∃ x, v = i x
    · obtain ⟨x, rfl⟩ := h
      obtain ⟨S, hs, hit⟩ := A.targets x
      refine ⟨S.map j, by rwa [card_map], ?_⟩
      rintro _ ⟨z, y, eq, rfl, e⟩
      exact mem_map_of_mem j (hit y (i.injective eq ▸ e))
    · exact ⟨∅, by simp, fun _ ⟨x, _, e, _, _⟩ => (h ⟨x, e⟩).elim⟩

end Routing

open Memory.Extraction (Reservation Plan Beat Stamp)
open Register.Factory.Layout (Frames)

abbrev table (m T : ℕ) := Reservation.series (checks m) T

abbrev Location (m T : ℕ) := (table m T).Event

noncomputable instance locationEq (m T : ℕ) : DecidableEq (Location m T) := Classical.decEq _

noncomputable local instance nodesEq (m T : ℕ) : DecidableEq (Nodes m T) := Classical.decEq _

noncomputable def contacts (m T : ℕ) : Contact (Location m T) (Nodes m T) 357 17 :=
  Bell.base ((checks m).series T) (table m T)

variable {m T : ℕ} {Ω : Type}
    (path : Ω → Finset (Location m T)) (labels : Ω → Location m T → Stamp)

noncomputable def draw (ω : Ω) : Ledger m T :=
  Plan.draw ((table m T).path path) (fun w => (table m T).expand (labels w)) ω

theorem at_location (ω : Ω) (e : Location m T) :
    let p := (table m T).place e
    draw path labels ω p.1 p.2 = if e ∈ path ω then labels ω e else 0 :=
  Reservation.occurs _ _ _ _ _

theorem covered (ω : Ω) :
    (history (draw path labels ω)).On (((contacts m T).reached path ω).map address) := by
  apply support
  intro v hv
  have h := ((checks m).series T).hit ((table m T).path path)
    (fun w => (table m T).expand (labels w)) ω v (mem_filter.mpr ⟨mem_univ _, Or.inr hv⟩)
  obtain ⟨l, hl, he⟩ := h
  obtain ⟨x, hx, rfl⟩ := mem_map.mp he
  exact mem_map_of_mem address (Bell.Contact.sees (contacts m T) path hx hl)

end LatticeSurgery.Seam.Parallel.Merged
