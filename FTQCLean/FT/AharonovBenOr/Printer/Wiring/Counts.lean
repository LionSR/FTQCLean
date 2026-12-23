/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Slices

/-!
# Recovering gate multiplicity and elapsed time from incidence alone
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

theorem record_names (u : Net G J A B) (t : ℕ) (z : A → Tip G J E) :
    (diagram u t z).2.map (fun p => p.2.1) = ↑u.events := by
  induction u generalizing t with
  | gate =>
    rw [diagram, Multiset.map_singleton]
    rfl
  | thenDo u v hu hv =>
    rw [diagram, Multiset.map_add, hu, hv, Multiset.coe_add, Net.events]
  | both u v hu hv =>
    rw [diagram, Multiset.map_add, hu, hv, Multiset.coe_add, Net.events]
  | wires u i o hu => exact hu t _

theorem last_record (u : Net G J A B) (t : ℕ) (z : A → Tip G J E) :
    ∃ p ∈ (diagram u t z).2, p.1 + 1 = t + u.ticks := by
  induction u generalizing t with
  | gate k g =>
    exact ⟨(t, k, ⟨g, z⟩), Multiset.mem_singleton_self _, rfl⟩
  | thenDo u v _ hv =>
    obtain ⟨p, hp, he⟩ := hv (t + u.ticks) (diagram u t z).1
    exact ⟨p, Multiset.mem_add.mpr (Or.inr hp), he.trans (Nat.add_assoc _ _ _)⟩
  | both u v hu hv =>
    rcases le_total v.ticks u.ticks with e | e
    · obtain ⟨p, hp, he⟩ := hu t (fun i => z (.inl i))
      exact ⟨p, Multiset.mem_add.mpr (Or.inl hp), by rw [Net.ticks, max_eq_left e, he]⟩
    obtain ⟨p, hp, he⟩ := hv t (fun i => z (.inr i))
    exact ⟨p, Multiset.mem_add.mpr (Or.inr hp), by rw [Net.ticks, max_eq_right e, he]⟩
  | wires u i o hu => exact hu t _

theorem diagram_ticks {u : Net G J A B} {v : Net G J C D}
    {z : A → Tip G J E} {w : C → Tip G J E}
    (h : (diagram u t z).2 = (diagram v t w).2) : u.ticks = v.ticks := by
  obtain ⟨p, hp, ep⟩ := last_record u t z
  obtain ⟨q, hq, eq⟩ := last_record v t w
  rw [h] at hp
  rw [← h] at hq
  have a := record_bounds v t w p hp
  have b := record_bounds u t z q hq
  omega

theorem diagram_events {u : Net G J A B} {v : Net G I C D}
    {z : A → Tip G L E} {w : C → Tip G L E} {f : J → L} {g : I → L}
    (h : (diagram (u.index f) t z).2 = (diagram (v.index g) t w).2) :
    (u.events.map f).Perm (v.events.map g) := by
  apply Multiset.coe_eq_coe.mp
  rw [← Net.events_index, ← Net.events_index, ← record_names _ t z, ← record_names _ t w, h]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
