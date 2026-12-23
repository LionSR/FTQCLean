/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Occupancy

/-!
# All three resource counts from the finite node list
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

namespace PinTable

def duration (a : PinTable G) : ℕ :=
  (a.nodes.map Prod.fst).toFinset.sup (fun t => t + 1)

def workspace (a : PinTable G) : ℕ :=
  (range a.duration).sup (occupancy a.nodes)

end PinTable

variable {u : Rows G J A B} {x : A → ℕ} {y : B → ℕ} {a : PinTable G}

theorem FitsTable.locations (h : FitsTable a u x y) :
    a.nodes.card = u.net.events.length := by
  obtain ⟨f, he, _⟩ := h.records
  have hs := congrArg Multiset.card
    (record_names (u.net.index f) 0 (E := ℕ) (Sum.inl ∘ x))
  rw [he, Multiset.card_map, Multiset.coe_card, Net.events_index, List.length_map] at hs
  exact hs

theorem FitsTable.duration (h : FitsTable a u x y) :
    a.duration = u.net.ticks := by
  obtain ⟨f, he, _⟩ := h.records
  let z : A → Tip G ℕ ℕ := Sum.inl ∘ x
  unfold PinTable.duration
  rw [← he]
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hk)
    have b := record_bounds (u.net.index f) 0 z p hp
    rw [Net.ticks_index] at b
    omega
  obtain ⟨p, hp, he⟩ := last_record (u.net.index f) 0 z
  rw [Net.ticks_index, zero_add] at he
  apply Finset.le_sup_of_le (b := p.1)
  · exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨p, hp, rfl⟩)
  exact he.symm.le

theorem FitsTable.workspace (h : FitsTable a u x y) :
    a.workspace = u.net.space := by
  obtain ⟨f, he, _⟩ := h.records
  obtain ⟨ha, k, hk, _, hp⟩ := peak_workspace u f 0 (E := ℕ) (Sum.inl ∘ x)
  rw [PinTable.workspace, h.duration, ← he]
  rw [zero_add] at hk
  exact le_antisymm (Finset.sup_le fun j _ => ha j)
    (Finset.le_sup_of_le (mem_range.mpr hk) hp.symm.le)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
