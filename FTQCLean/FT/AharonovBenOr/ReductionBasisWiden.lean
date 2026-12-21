/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.ReductionReadLoader
import FTQCLean.FT.AharonovBenOr.ReductionReadRoom

/-!
# Reusing the slot width across different parents

A gate, a loading operation and a decoding operation never have
the same parent. Embedding each of their slot sets in the same
maximum saves a sum in the base of the threshold estimate.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
variable {n w p : ℕ} (i : Fin m ↪ Fin n)

def widen (h : m ≤ n) : Fin m ↪ Fin n :=
  ⟨fun a => ⟨a.val, a.isLt.trans_le h⟩,
    fun _ _ he => Fin.ext (congrArg (@Fin.val n) he)⟩

namespace Book

def widen (P : Book G S m) (i : Fin m ↪ Fin n) : Book G S n where
  recipe g := (P.recipe g).index i

theorem LocalRule.widen (h : P.LocalRule c.cut k) :
    (P.widen i).LocalRule c.cut k := by
  intro g a ha
  rw [Book.widen, Net.path_index]
  exact h g _ ((tally_index i a).trans ha)

theorem Aligned.widen {D : Companion G} (h : P.Aligned D) :
    (P.widen i).Aligned D := fun e => (h e).index i

theorem Schedule.widen (h : P.Schedule w p) : (P.widen i).Schedule w p where
  once g := by
    rw [Book.widen, Net.events_index]
    exact (h.once g).map i.injective
  timed g := (Net.timed_index _ _).mpr (h.timed g)
  ticks g := (Net.ticks_index _ _).trans (h.ticks g)
  space g := (Net.space_index _ _).trans_le (h.space g)

end Book

namespace Reader

def widen (L : Reader G S m) (i : Fin m ↪ Fin n) : Reader G S n where
  body := L.body.index i
  last := L.last.trans i
  fresh := by
    intro j hj
    rw [Net.events_index] at hj
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hj
    exact L.fresh j (i.injective he ▸ ha)
  once := by rw [Net.events_index]; exact L.once.map i.injective
  timed := (Net.timed_index _ _).mpr L.timed
  vote := L.vote

variable {L : Reader G S m}

theorem Writes.widen (h : L.Writes c k) : (L.widen i).Writes c k := by
  intro a ha
  rw [Reader.widen, Net.path_index]
  exact h _ ((tally_index i a).trans ha)

theorem Correct.widen (h : L.Correct c k) : (L.widen i).Correct c k := by
  intro a ha
  rw [Reader.widen, Net.path_index]
  exact h _ ((tally_index i a).trans ha)

theorem install_writes (u : Script G S S) (m : ℕ) (ht : u.Timed) (q : Q)
    (hc : LinearWrites c) (hr : Supplies c k u) :
    (install u m ht q).Writes c k := by
  apply writes_of_supplies _ hc
  change Supplies c k ((Script.place u _).index (bodySlot u m)).forget
  rwa [Net.forget_index, Script.place_forget]

end Reader

end

end FTQCLean.AharonovBenOr.LevelReduction
