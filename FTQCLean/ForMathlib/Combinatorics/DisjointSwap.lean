/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union

/-!
# Exchanging entries between rows

Place sets into slots, `q` per row. A partial placement counts
only some slots. To count another slot, exchange its contents
with a slot whose entire row can take the new set, and whose
contents are themselves compatible with the entire old row.
-/

open Finset

namespace DisjointBatches

variable {I V : Type*} [DecidableEq V] {q m c : ℕ}
  (X : I → Finset V) (E : Fin q × I → Finset V)

def row (f : Equiv.Perm (Fin q × I)) (i : I) :=
  X i ∪ univ.biUnion fun r => E (f (r, i))

def Valid (s : Finset (Fin q × I)) (f : Equiv.Perm (Fin q × I)) :=
  ∀ x ∈ s, Disjoint (X x.2) (E (f x)) ∧
    ∀ y ∈ s, x.2 = y.2 → x ≠ y → Disjoint (E (f x)) (E (f y))

variable {X E} {s : Finset (Fin q × I)} {f : Equiv.Perm (Fin q × I)}

private theorem slot {i : I} {x : Fin q × I} (h : x.2 = i) :
    E (f x) ⊆ row X E f i := by
  subst i
  exact (subset_biUnion_of_mem (fun r => E (f (r, x.2))) (mem_univ x.1)).trans
    subset_union_right

private theorem Valid.exchange [DecidableEq I] (h : Valid X E s f) {a b : Fin q × I}
    (ha : Disjoint (row X E f a.2) (E (f b))) (hb : Disjoint (row X E f b.2) (E (f a))) :
    Valid X E (insert a s) ((Equiv.swap a b).trans f) := by
  let g := (Equiv.swap a b).trans f
  have moved (x) (hx : x = a ∨ x = b) : Disjoint (row X E f x.2) (E (g x)) := by
    rcases hx with rfl | rfl
    · simpa [g] using ha
    simpa [g] using hb
  have kept (x) (hx : ¬(x = a ∨ x = b)) (hi : x ∈ insert a s) : g x = f x ∧ x ∈ s := by
    rw [not_or] at hx
    exact ⟨by simp [g, Equiv.swap_apply_of_ne_of_ne hx.1 hx.2],
      (mem_insert.mp hi).resolve_left hx.1⟩
  have fits (x y) (hx : x = a ∨ x = b) (he : x.2 = y.2) (hn : x ≠ y) :
      Disjoint (E (g x)) (E (g y)) := by
    apply (moved x hx).symm.mono_right
    refine slot (f := f) (x := Equiv.swap a b y) ?_
    by_cases hya : y = a
    · subst y
      rw [Equiv.swap_apply_left, hx.resolve_left hn]
    by_cases hyb : y = b
    · subst y
      rw [Equiv.swap_apply_right, hx.resolve_right hn]
    rw [Equiv.swap_apply_of_ne_of_ne hya hyb, he]
  intro x hi
  by_cases hx : x = a ∨ x = b
  · exact ⟨(moved x hx).mono_left subset_union_left, fun y _ => fits x y hx⟩
  obtain ⟨hg, hs⟩ := kept x hx hi
  change Disjoint _ (E (g x)) ∧ ∀ y ∈ insert a s, _ → _ → Disjoint (E (g x)) (E (g y))
  refine ⟨hg.symm ▸ (h x hs).1, ?_⟩
  intro y hj he hn
  by_cases hy : y = a ∨ y = b
  · exact (fits y x hy he.symm (Ne.symm hn)).symm
  obtain ⟨hk, ht⟩ := kept y hy hj
  rw [hg, hk]
  exact (h x hs).2 y ht he hn

/-- Maximize the number of slots in a valid partial placement. -/
theorem of_exchange [Fintype I] (h : ∀ (g : Equiv.Perm (Fin q × I)) (a : Fin q × I),
    ∃ b : Fin q × I, Disjoint (row X E g a.2) (E (g b)) ∧
      Disjoint (row X E g b.2) (E (g a))) :
    ∃ g, Valid X E univ g := by
  classical
  let U := univ.filter fun s => ∃ g, Valid X E s g
  have hu : U.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, Equiv.refl _, by simp [Valid]⟩⟩
  obtain ⟨s, hs, hm⟩ := exists_max_image U card hu
  obtain ⟨g, hg⟩ := (mem_filter.mp hs).2
  suffices s = univ from ⟨g, this ▸ hg⟩
  apply eq_univ_of_forall
  intro a
  by_contra hn
  obtain ⟨b, ha, hb⟩ := h g a
  have he := hm (insert a s) (mem_filter.mpr ⟨mem_univ _, _, hg.exchange ha hb⟩)
  rw [card_insert_of_notMem hn] at he
  exact (Nat.not_succ_le_self _ he).elim

end DisjointBatches
