/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Loss

/-!
# Every marked selector is paid at its actual candidate producers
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

variable [DecidableEq J] (u : Net G J C (grid Q S))

def reach : J ⊕ S → Finset J
  | .inl j => {j}
  | .inr i => univ.image fun a : Q => producer u (a, i)

def depend (j : J) : Finset (J ⊕ S) :=
  insert (.inl j) ((univ.filter fun i => producer u i = j).image fun i => .inr i.2)

theorem sees (i : J ⊕ S) (j : J) : j ∈ reach u i ↔ i ∈ depend u j := by
  rcases i with i | i
  · simp [reach, depend, eq_comm]
  simp only [reach, depend, mem_image, mem_univ, true_and, mem_insert, Sum.inr_ne_inl,
    false_or, Sum.inr.injEq, mem_filter]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨(a, i), ha, rfl⟩
  rintro ⟨⟨a, i⟩, ha, rfl⟩
  exact ⟨a, ha⟩

theorem reach_card (i : J ⊕ S) : (reach u i).card ≤ Fintype.card Q + 1 := by
  rcases i with i | i
  · simp [reach]
  refine card_image_le.trans ?_
  rw [card_univ]
  exact Nat.le_succ _

theorem depend_card (hg : G.Bounded w) (hu : u.events.Nodup) (j : J) :
    (depend u j).card ≤ w + 1 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) _)
  have he := producer_size hg u hu j
  rwa [sum_boole] at he

def graph (hg : G.Bounded w) (hu : u.events.Nodup) :
    Incidence (J ⊕ S) J (Fintype.card Q + 1) (w + 1) :=
  ⟨reach u, depend u, sees u, reach_card u, depend_card u hg hu⟩

theorem last_reached (hg : G.Bounded w) (hu : u.events.Nodup)
    (F : Finset (J ⊕ S)) (i : grid Q S) (hi : Sum.inr i.2 ∈ F) :
    producer u i ∈ (graph u hg hu).mark F :=
  mem_biUnion.mpr ⟨.inr i.2, hi, mem_image.mpr ⟨i.1, mem_univ _, rfl⟩⟩

theorem self_reached (hg : G.Bounded w) (hu : u.events.Nodup)
    (F : Finset (J ⊕ S)) (j : J) (hj : Sum.inl j ∈ F) :
    j ∈ (graph u hg hu).mark F :=
  mem_biUnion.mpr ⟨.inl j, hj, mem_singleton_self _⟩

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
