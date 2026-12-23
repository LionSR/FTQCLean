/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Channels
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Size

/-!
# Disjointness and occupancy with the following circuit and terminal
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

variable (z : Relay x t) [Nonempty S] (u : Net G J C (grid Q S))
    (v : Net G J (grid Q S) B) (a : Net G J B R)

theorem board_active {j : J} (hj : Sum.inl j ∈ (board z S J u).events) : j ∈ u.events := by
  rw [board, junction, Net.events, Net.events, Net.events, wireIn, wireOut,
    Net.events_index, Net.events_index, Net.events_index, (embed_clock _ _).events] at hj
  rcases List.mem_append.mp hj with hh | hh
  · rcases List.mem_append.mp hh with hc | hc
    · obtain ⟨_, _, he⟩ := List.mem_map.mp hc
      exact False.elim (Sum.inr_ne_inl he)
    obtain ⟨_, h, he⟩ := List.mem_map.mp hc
    exact Sum.inl.inj he ▸ h
  obtain ⟨_, _, he⟩ := List.mem_map.mp hh
  exact False.elim (Sum.inr_ne_inl he)

def original (u : Net G J C (grid Q S)) (v : Net G J (grid Q S) B) (a : Net G J B R) :=
  (u.thenDo v).thenDo a

theorem order_events : (finished z u v a).events =
    (board z S J u).events ++ (v.events ++ a.events).map (left z S J) := by
  rw [finished, run, Net.events, Net.events, continueOn, continueOn, Net.events_index,
    Net.events_index, (embed_clock _ _).events, (embed_clock _ _).events,
    List.map_append, List.append_assoc]

theorem finished_once (hn : (original u v a).events.Nodup) :
    (finished z u v a).events.Nodup := by
  rw [original, Net.events, Net.events, List.append_assoc, List.nodup_append] at hn
  rw [order_events, List.nodup_append]
  refine ⟨board_once _ _ _ _ hn.1, hn.2.1.map (left z S J).injective, ?_⟩
  intro i hi j hj he
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
  subst i
  exact hn.2.2 _ (board_active z u hi) _ hk rfl

theorem finished_size :
    (finished z u v a).events.length ≤
      (original u v a).events.length + Fintype.card S * (Stored.allowance t + 1) := by
  rw [order_events, List.length_append, List.length_map, List.length_append,
    original, Net.events, Net.events, List.length_append, List.length_append]
  have := board_size z S J u
  omega

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
