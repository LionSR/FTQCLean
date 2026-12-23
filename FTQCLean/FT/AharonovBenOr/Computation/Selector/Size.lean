/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Clock

/-!
# Bounding the full interface in terms of its physical duration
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

theorem board_size (u : Net G J C (grid Q S)) :
    (board z S J u).events.length ≤
      u.events.length + Fintype.card S * (Stored.allowance t + 1) := by
  have hw := spread_once (picker G x) S (List.nodup_singleton _)
  have he := List.Nodup.length_le_card hw
  rw [Fintype.card_prod, Fintype.card_unit, mul_one] at he
  rw [board, junction, Net.events, Net.events, Net.events, wireIn, wireOut,
    Net.events_index, Net.events_index, Net.events_index, (stored_clock _ _).events,
    (embed_clock _ _).events, List.length_append, List.length_append, List.length_map,
    List.length_map, List.length_map, mul_add, mul_one]
  have := z.volume_net S
  omega

theorem board_space (u : Net G J C (grid Q S)) :
    (board z S J u).space ≤
      u.space + Fintype.card S * (Stored.allowance t + (1 + Fintype.card Q)) := by
  have he : (picker G x).space = 1 + Fintype.card Q := by
    change max (Fintype.card (Unit ⊕ Q)) (Fintype.card Q) = _
    rw [Fintype.card_sum, Fintype.card_unit]
    omega
  rw [board, junction, Net.space, Net.space, Net.space, wireIn, wireOut,
    Net.space_index, Net.space_index, Net.space_index, (stored_clock _ _).space,
    (embed_clock _ _).space, (spread _ _).width, he,
    mul_add (Fintype.card S) (Stored.allowance t)]
  have := z.width_net S
  omega

omit [Nonempty S] in
theorem board_pins :
    Fintype.card (side (grid z.pins S) C) ≤
      Fintype.card C + Fintype.card S * Stored.allowance t := by
  change Fintype.card ((z.pins × S) ⊕ C) ≤ _
  rw [Fintype.card_sum, Fintype.card_prod, add_comm, mul_comm]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ z.copies) _

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
