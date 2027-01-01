/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Pattern

/-!
# Counting the two compulsory pieces of the logical row

The first preparation and the last correction use distinct
reservations, including when there are no intervening stages.
-/

open Finset Matrix SurfaceComputation
open HGP.OpenPatch (Qubit)
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

open SurfaceComputation.Window FrameDem

open Wiring

variable {m b n : ℕ}

noncomputable def firstMap (m : ℕ) : Qubit m m ↪ Site m :=
  ⟨startAt (square m) 0, fun _ _ h => eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2⟩

noncomputable def finalMap (m : ℕ) : Qubit m m ↪ Site m :=
  ⟨Patch.last (square m), fun _ _ h => Sum.inr.inj h⟩

noncomputable def pins (m b n : ℕ) : Finset (Site m) :=
  (F2.support (path m b 0)).map (firstMap m) ∪
    (F2.support (tail m b n)).map (finalMap m)

theorem covers (S : Finset (Site m)) :
    pins m b n ⊆ S ↔ Ends (square m) (plan m b n) S := by
  rw [pins, union_subset_iff, Ends]
  have c (x : Qubit m m → F2) (e : Qubit m m ↪ Site m) :
      (F2.support x).map e ⊆ S ↔ ∀ q, x q ≠ 0 → e q ∈ S := by
    constructor
    · exact fun h q hq => h (mem_map.mpr ⟨q,F2.mem_support.mpr hq,rfl⟩)
    intro h a ha
    obtain ⟨q,hq,rfl⟩ := mem_map.mp ha
    exact h q (F2.mem_support.mp hq)
  rw [c, c]
  rfl

theorem pins_card (size : n + 2 * (b + 2) = m + 1) :
    (pins m b n).card = 2 * (b + 2) := by
  have d : Disjoint ((F2.support (path m b 0)).map (firstMap m))
      ((F2.support (tail m b n)).map (finalMap m)) := by
    apply disjoint_left.mpr
    intro q h g
    obtain ⟨x,_,rfl⟩ := mem_map.mp h
    obtain ⟨y,_,v⟩ := mem_map.mp g
    exact Sum.inr_ne_inl v
  rw [pins, card_union_of_disjoint d, card_map, card_map, F2.card_support,
    F2.card_support, path, tail, (lengths (m := m) (b + 2 + 0) (by omega)).1,
    (lengths (m := m) (b + 2 + n) (by omega)).2]
  omega

theorem separate_pins (i : Fin (rounds m + 1)) (c : RZ m m) :
    (square m).readAt i c ∉ pins m b n := by
  intro h
  rcases mem_union.mp h with h|h
  · obtain ⟨q,_,a⟩ := mem_map.mp h
    exact Sum.inl_ne_inr (Prod.mk.inj (Sigma.mk.inj (Sum.inl.inj a)).1).2
  obtain ⟨q,_,a⟩ := mem_map.mp h
  exact Sum.inr_ne_inl a

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row
