/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Ledger

/-!
# A one-tick increase in the complete physical schedule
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

theorem finished_time (ht : (original u v a).Timed) (he : u.ticks = t) :
    (finished z u v a).Timed ∧ (finished z u v a).ticks = (original u v a).ticks + 1 := by
  obtain ⟨hb, hc⟩ := board_timed z S J u ht.1.1 he
  refine ⟨⟨⟨hb, (Net.timed_index _ _).mpr ((embed_clock x v).timed ht.1.2)⟩,
    (Net.timed_index _ _).mpr ((embed_clock x a).timed ht.2)⟩, ?_⟩
  rw [finished, run, Net.ticks, Net.ticks, hc, continueOn, continueOn, Net.ticks_index,
    Net.ticks_index, (embed_clock _ _).ticks, (embed_clock _ _).ticks, original, Net.ticks,
    Net.ticks, he]
  omega

theorem finished_space :
    (finished z u v a).space ≤ (original u v a).space +
      Fintype.card S * (Stored.allowance t + (1 + Fintype.card Q)) := by
  rw [finished, run, Net.space, Net.space, continueOn, continueOn, Net.space_index,
    Net.space_index, (embed_clock _ _).space, (embed_clock _ _).space, original, Net.space,
    Net.space]
  have := board_space z S J u
  omega

omit [Nonempty S] in
theorem prefix_once (hn : (original u v a).events.Nodup) : u.events.Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp hn).1).1

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
