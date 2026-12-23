/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.Occupied
import FTQCLean.FT.AharonovBenOr.Network.Response.MixedBound

/-!
# Enumerate exactly the live locations of a substituted circuit
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
namespace Net

variable [DecidableEq J]

abbrev Live (u : Net G J A B) := ↥u.events.toFinset

def enumerate (u : Net G J A B) (i : J) : u.Live :=
  if h : i ∈ u.events then ⟨i, List.mem_toFinset.mpr h⟩
  else ⟨u.has_event.choose, List.mem_toFinset.mpr u.has_event.choose_spec⟩

def packed (u : Net G J A B) : Net G u.Live A B := u.index u.enumerate

theorem enumerate_val {u : Net G J A B} {i : J} (hi : i ∈ u.events) :
    (u.enumerate i).val = i := by
  simp only [enumerate, hi, ↓reduceDIte]

theorem packed_numbered {u : Net G J A B} (hu : u.events.Nodup) : u.packed.Numbered := by
  constructor
  · rw [packed, events_index]
    refine List.Nodup.map_on (fun i hi j hj h => ?_) hu
    rw [← enumerate_val hi, ← enumerate_val hj, h]
  intro j
  rw [packed, events_index]
  have hj := List.mem_toFinset.mp j.property
  exact List.mem_map.mpr ⟨j.val, hj, Subtype.ext (enumerate_val hj)⟩

theorem packed_length (u : Net G J A B) : u.packed.events.length = u.events.length := by
  rw [packed, events_index, List.length_map]

theorem packed_timed (u : Net G J A B) : u.packed.Timed ↔ u.Timed := timed_index _ _
theorem packed_space (u : Net G J A B) : u.packed.space = u.space := space_index _ _
theorem packed_ticks (u : Net G J A B) : u.packed.ticks = u.ticks := ticks_index _ _

theorem packed_run (u : Net G J A B) (d : Hardware G u.Live) :
    u.packed.run (fun _ => true) d = u.run (fun _ => true) (d.via u.enumerate) :=
  run_index _ _ _ _ _ fun _ _ => rfl

omit [DecidableEq J] in
theorem ideal_index {I : Type} (u : Net G J A B) (e : J → I) :
    (u.index e).ideal = u.ideal :=
  run_index _ _ _ _ _ fun _ _ => rfl

theorem packed_ideal (u : Net G J A B) : u.packed.ideal = u.ideal := ideal_index _ _

end Net

theorem Hardware.Close.via {I : Type} {a : ℝ} {d : Hardware G I} (h : d.Close a)
    (e : J → I) : (d.via e).Close a :=
  fun i g => h (e i) g

end

end FTQCLean.AharonovBenOr.LevelReduction
