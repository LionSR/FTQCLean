/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Circuit.Core.Layer

/-!
# Charged locations in a parallel layer

An occupied cell is one operation, irrespective of its number of outputs.
Free sites each have one onsite operation, including identity waits. The
locations incident on a set of sites therefore number at most its cardinality.
-/

open Finset ManyBody

namespace QuantumCircuit.Layer

variable {S : Type} [Fintype S] [DecidableEq S] {Γ : Geometry S}
variable {G : Finset S → (S → Type) → (S → Type) → Type 1} {X Y : S → Type}

abbrev Location (L : Layer Γ G X Y) := ↥L.cells ⊕ L.Free

def Location.sites (L : Layer Γ G X Y) : L.Location → Finset S
  | .inl b => Γ.cell b.val
  | .inr w => {w.val}

noncomputable def locationAt (L : Layer Γ G X Y) (w : S) : L.Location :=
  if h : w ∈ L.cells.biUnion Γ.cell then
    .inl ⟨(mem_biUnion.mp h).choose,(mem_biUnion.mp h).choose_spec.1⟩
  else .inr ⟨w,h⟩

omit [Fintype S] in
theorem locationAt_eq (L : Layer Γ G X Y) (v : L.Location) (w : S) (hit : w ∈ v.sites L) :
    L.locationAt w = v := by
  rcases v with b|v
  · have h : w ∈ L.cells.biUnion Γ.cell := mem_biUnion.mpr ⟨b.val,b.property,hit⟩
    rw [locationAt,dite_eq_left h]
    congr 1
    apply Subtype.ext
    by_contra ne
    exact disjoint_left.mp (L.pairwiseDisjoint (mem_biUnion.mp h).choose_spec.1 b.property ne)
      (mem_biUnion.mp h).choose_spec.2 hit
  · obtain rfl := mem_singleton.mp hit
    simp [locationAt,v.property]

open scoped Classical in
theorem card_locations_meeting_le (L : Layer Γ G X Y) (A : Finset S) :
    #(univ.filter fun z : L.Location => ∃ w ∈ A, w ∈ z.sites L) ≤ #A := by
  classical
  apply (card_le_card (t := A.image L.locationAt) ?_).trans card_image_le
  intro z hz
  obtain ⟨w,hw,hit⟩ := (mem_filter.mp hz).2
  exact mem_image.mpr ⟨w,hw,L.locationAt_eq z w hit⟩

end QuantumCircuit.Layer
