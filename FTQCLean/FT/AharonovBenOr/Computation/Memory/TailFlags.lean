/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Tail
import FTQCLean.FT.AharonovBenOr.Foundation.SignedRecursiveClock

/-!
# Occurrence masks for a final vote after a full level
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

open SignedClock

def Hits (F : Finset J) (d : J → Bool) := ∀ j, d j = true → j ∈ F

theorem Hits.up [Fintype J] [DecidableEq J] {F : Finset (J × Fin m)}
    {d : J × Fin m → Bool} (h : Hits F d) :
    Hits (promote 1 F) (Book.promote 1 d) := by
  intro j hj
  rw [Book.promote, decide_eq_true_eq, tally_eq_filter_card] at hj
  exact mem_filter.mpr ⟨mem_univ _, hj.trans_le (card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _, h (j, i) (mem_filter.mp hi).2⟩)⟩

theorem Hits.left {F : Finset (J ⊕ I)} {d : J ⊕ I → Bool} (h : Hits F d) :
    Hits F.toLeft (d ∘ Sum.inl) :=
  fun i hi => mem_toLeft.mpr (h (.inl i) hi)

theorem Hits.none {F : Finset (J ⊕ I)} {d : J ⊕ I → Bool} (h : Hits F d)
    (he : ¬ F.toRight.Nonempty) : ∀ i, (d ∘ Sum.inr) i = false :=
  fun i => Bool.eq_false_iff.mpr fun hi => he ⟨i, mem_toRight.mpr (h (.inr i) hi)⟩

theorem separate (u : Circuit x J A B) (v : Circuit x I B C)
    (hu : u.events.Nodup) (hv : v.events.Nodup) :
    ((u.index (Sum.inl : J → J ⊕ I)).thenDo (v.index Sum.inr)).events.Nodup := by
  rw [Net.events, Net.events_index, Net.events_index]
  refine List.nodup_append.mpr ⟨hu.map Sum.inl_injective, hv.map Sum.inr_injective, ?_⟩
  intro a ha b hb he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
  exact Sum.inl_ne_inr he

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
