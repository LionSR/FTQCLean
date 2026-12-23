/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Install
import FTQCLean.FT.AharonovBenOr.Network.Induction.Allocation
import FTQCLean.FT.AharonovBenOr.Network.Response.Alignment

/-!
# Making room for future decoders

Enlarging the child slot type preserves every local proof, the
companion alignment, and the schedule. No operation is inserted
at an unused slot.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
namespace Book

variable {w p : ℕ} (u : Script G S S)

def keep (m : ℕ) : Fin m ↪ Fin (Reader.slots u m) :=
  ⟨fun i => ⟨i.val, by unfold Reader.slots; omega⟩,
    fun _ _ h => Fin.ext (congrArg (@Fin.val (Reader.slots u m)) h)⟩

def room (P : Book G S m) (u : Script G S S) : Book G S (Reader.slots u m) where
  recipe g := (P.recipe g).index (keep u m)

theorem LocalRule.room (h : P.LocalRule c.cut k) :
    (P.room u).LocalRule c.cut k := by
  intro g a ha
  rw [Book.room, Net.path_index]
  exact h g _ ((tally_index (keep u m) a).trans ha)

theorem Aligned.room {D : Companion G} (h : P.Aligned D) :
    (P.room u).Aligned D := fun e => (h e).index (keep u m)

theorem Schedule.room (h : P.Schedule w p) : (P.room u).Schedule w p where
  once g := by
    rw [Book.room, Net.events_index]
    exact (h.once g).map (keep u m).injective
  timed g := (Net.timed_index _ _).mpr (h.timed g)
  ticks g := (Net.ticks_index _ _).trans (h.ticks g)
  space g := (Net.space_index _ _).trans_le (h.space g)

end Book

end

end FTQCLean.AharonovBenOr.LevelReduction
