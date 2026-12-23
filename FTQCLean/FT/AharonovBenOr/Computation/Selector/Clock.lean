/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Names

/-!
# Occupied widths and exact times across the selection interface
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

variable (z : Relay x t) (S : Ports) (J : Type) [Nonempty S]

theorem board_once (u : Net G J C (grid Q S)) (hn : u.events.Nodup) :
    (board z S J u).events.Nodup := by
  have hw := spread_once (picker G x) S (List.nodup_singleton _)
  rw [board, junction, Net.events, Net.events, Net.events, wireIn, wireOut,
    Net.events_index, Net.events_index, Net.events_index, (stored_clock _ _).events,
    (embed_clock _ _).events]
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨(z.once_net S).map (cell z S J).injective, hn.map (left z S J).injective, ?_⟩,
    hw.map (tip z S J).injective, ?_⟩
  · intro a ha b hb he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    exact Sum.inr_ne_inl he
  intro a ha b hb he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    exact Sum.inl_ne_inr (Prod.mk.inj (Sum.inr.inj he)).2
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  exact Sum.inl_ne_inr he

theorem board_timed (u : Net G J C (grid Q S)) (ht : u.Timed) (he : u.ticks = t) :
    (board z S J u).Timed ∧ (board z S J u).ticks = t + 1 := by
  let r := spread (picker G x) S
  have h₁ := stored_clock G (z.net S)
  have h₂ := embed_clock x u
  constructor
  · refine ⟨⟨(Net.timed_index _ _).mpr (h₁.timed (z.timed_net S)),
      (Net.timed_index _ _).mpr (h₂.timed ht), ?_⟩,
      (Net.timed_index _ _).mpr (r.timed trivial)⟩
    rw [wireIn, Net.ticks_index, Net.ticks_index, h₁.ticks, h₂.ticks, z.clock_net, he]
  rw [board, junction, Net.ticks, Net.ticks, Net.ticks, wireIn, wireOut,
    Net.ticks_index, Net.ticks_index, Net.ticks_index, h₁.ticks, h₂.ticks,
    z.clock_net, he, max_self]
  exact congrArg (t + ·) r.time

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
