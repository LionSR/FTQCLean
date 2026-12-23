/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.Masked

/-!
# Prune unused labels before the signed expansion

The assigned indices are precisely the occupied locations.
Renaming changes neither the physical circuit nor its time or space.
The mask commutes with the original padded fault tree on every
gate that actually occurs.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open PhysicalClock SignedClock

namespace Book

variable [DecidableEq J] (P : Book G S m)

theorem occupied {u : Net G J A B} {i : sites m r J} (hi : i ∈ (P.compile r u).events) :
    address m r J i ∈ P.locations r u :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, hi, rfl⟩)

def number (r : ℕ) (u : Net G J A B) (i : sites m r J) : P.Occurrence r u :=
  if h : address m r J i ∈ P.locations r u then ⟨address m r J i, h⟩
  else ⟨address m r J (P.compile r u).has_event.choose,
    P.occupied (P.compile r u).has_event.choose_spec⟩

theorem number_val {u : Net G J A B} {i : sites m r J} (hi : i ∈ (P.compile r u).events) :
    (P.number r u i).val = address m r J i := by
  simp only [number, P.occupied hi, ↓reduceDIte]

def physical (r : ℕ) (u : Net G J A B) :
    Net G (P.Occurrence r u) (region S r A) (region S r B) :=
  (P.compile r u).index (P.number r u)

theorem physical_numbered {u : Net G J A B} (hn : (P.compile r u).events.Nodup) :
    (P.physical r u).Numbered := by
  constructor
  · rw [physical, Net.events_index]
    refine List.Nodup.map_on (fun i hi j hj h => ?_) hn
    apply (address m r J).injective
    rw [← P.number_val hi, ← P.number_val hj, h]
  · intro j
    obtain ⟨i, hi, he⟩ := List.mem_map.mp (List.mem_toFinset.mp j.property)
    rw [physical, Net.events_index]
    exact List.mem_map.mpr ⟨i, hi, Subtype.ext ((P.number_val hi).trans he)⟩

theorem physical_resources (r : ℕ) (u : Net G J A B) :
    (P.physical r u).ticks = (P.compile r u).ticks ∧
      (P.physical r u).space = (P.compile r u).space ∧
      (P.physical r u).events.length = (P.compile r u).events.length := by
  simp [physical, Net.events_index, Net.ticks_index, Net.space_index]

theorem physical_mask (u : Net G J A B) (F : Finset (P.Occurrence r u))
    (i : sites m r J) (hi : i ∈ (P.compile r u).events) :
    enabled (mask (fun _ => .actual) F) (P.number r u i) = P.flag u F i := by
  rw [Bool.eq_iff_iff, P.flagged, ← P.number_val hi]
  simp [enabled, mask]

theorem physical_response (u : Net G J A B) (F : Finset (P.Occurrence r u)) :
    (P.physical r u).response (enabled (mask (fun _ => .actual) F)) =
      (P.compile r u).response (P.flag u F) := by
  exact Net.response_index _ _ _ _ (P.physical_mask u F)

end Book

end

end FTQCLean.AharonovBenOr.LevelReduction
