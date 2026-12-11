/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Basic

/-!
# The matching 2-approximation for vertex cover

A graph is given by a finite set of edges `E : Finset (V × V)` (orientation and loops are
irrelevant). A **matching** is a set of edges of `E` that pairwise share no endpoint; it is
**maximal** if every edge of `E` meets one of its endpoints.

* `VertexCoverApprox.isCover_verts`: the endpoints of a maximal matching form a vertex cover.
* `VertexCoverApprox.card_le_card_cover`: every matching is at most as large as every vertex cover.
* `VertexCoverApprox.card_verts_le`: a matching `M` has at most `2 |M|` endpoints.
* `VertexCoverApprox.exists_maximal`: maximal matchings exist (any maximum matching is maximal).
* `VertexCoverApprox.two_approx`: hence there is a vertex cover of size at most twice the minimum.
* `VertexCoverApprox.card_le_two_mul_maximal`: a maximal matching has at least half the size of a
  maximum matching.

## References

* F. Gavril (1974), as reported in M. R. Garey, D. S. Johnson, *Computers and Intractability*
  (1979), §6.1.
-/

open Finset

namespace VertexCoverApprox

variable {V : Type*} [DecidableEq V]

/-- `C` covers every edge of `E`. -/
def IsCover (E : Finset (V × V)) (C : Finset V) : Prop := ∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C

/-- Two edges share no endpoint. -/
def Disj (e f : V × V) : Prop := e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

/-- `M` is a matching in `E`. -/
def IsMatching (E M : Finset (V × V)) : Prop :=
  M ⊆ E ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disj e f

/-- The endpoints of the edges of `M`. -/
def verts (M : Finset (V × V)) : Finset V := M.image Prod.fst ∪ M.image Prod.snd

/-- `M` is a maximal matching in `E`. -/
def IsMaximal (E M : Finset (V × V)) : Prop :=
  IsMatching E M ∧ ∀ e ∈ E, e.1 ∈ verts M ∨ e.2 ∈ verts M

theorem isCover_verts {E M : Finset (V × V)} (h : IsMaximal E M) : IsCover E (verts M) :=
  h.2

theorem card_verts_le (M : Finset (V × V)) : (verts M).card ≤ 2 * M.card := by
  unfold verts
  refine (card_union_le _ _).trans ?_
  have := card_image_le (s := M) (f := Prod.fst)
  have := card_image_le (s := M) (f := Prod.snd)
  omega

omit [DecidableEq V] in
/-- **Weak duality.** A matching is no larger than a vertex cover. -/
theorem card_le_card_cover {E M : Finset (V × V)} (hM : IsMatching E M) {C : Finset V}
    (hC : IsCover E C) : M.card ≤ C.card := by
  classical
  let g : V × V → V := fun e => if e.1 ∈ C then e.1 else e.2
  have hg : ∀ e ∈ M, g e ∈ C := fun e he => by
    simp only [g]
    split_ifs with h
    · exact h
    · exact (hC e (hM.1 he)).resolve_left h
  refine card_le_card_of_injOn g (fun e he => hg e he) ?_
  intro e he f hf hef
  by_contra hne
  have hd := hM.2 e he f hf hne
  simp only [g] at hef
  obtain ⟨h1, h2, h3, h4⟩ := hd
  split_ifs at hef <;> contradiction

/-- A matching of maximum size is maximal. -/
theorem isMaximal_of_max {E M : Finset (V × V)} (hM : IsMatching E M)
    (hmax : ∀ M', IsMatching E M' → M'.card ≤ M.card) : IsMaximal E M := by
  refine ⟨hM, fun e he => ?_⟩
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have heM : e ∉ M := fun h => h1 (mem_union_left _ (mem_image_of_mem _ h))
  have hfst : ∀ f ∈ M, e.1 ≠ f.1 ∧ e.1 ≠ f.2 := fun f hf =>
    ⟨fun h => h1 (h ▸ mem_union_left _ (mem_image_of_mem _ hf)),
     fun h => h1 (h ▸ mem_union_right _ (mem_image_of_mem _ hf))⟩
  have hsnd : ∀ f ∈ M, e.2 ≠ f.1 ∧ e.2 ≠ f.2 := fun f hf =>
    ⟨fun h => h2 (h ▸ mem_union_left _ (mem_image_of_mem _ hf)),
     fun h => h2 (h ▸ mem_union_right _ (mem_image_of_mem _ hf))⟩
  have hM' : IsMatching E (insert e M) := by
    refine ⟨insert_subset he hM.1, fun a ha b hb hab => ?_⟩
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hab
    · exact ⟨(hfst b hb').1, (hfst b hb').2, (hsnd b hb').1, (hsnd b hb').2⟩
    · exact ⟨fun h => (hfst a ha').1 h.symm, fun h => (hsnd a ha').1 h.symm,
        fun h => (hfst a ha').2 h.symm, fun h => (hsnd a ha').2 h.symm⟩
    · exact hM.2 a ha' b hb' hab
  have := hmax _ hM'
  rw [card_insert_of_notMem heM] at this
  omega

/-- Maximal matchings exist. -/
theorem exists_maximal (E : Finset (V × V)) : ∃ M, IsMaximal E M := by
  classical
  obtain ⟨M, hM, hmax⟩ := exists_max_image (E.powerset.filter fun M => IsMatching E M) card
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, empty_subset _, by simp⟩⟩
  have hM' := (mem_filter.mp hM).2
  refine ⟨M, isMaximal_of_max hM' fun M' h' => hmax M' ?_⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr h'.1, h'⟩

/-- **The 2-approximation.** The endpoint set of a maximal matching is a vertex cover of size at
most twice that of any vertex cover. -/
theorem two_approx {E M : Finset (V × V)} (hM : IsMaximal E M) :
    IsCover E (verts M) ∧ ∀ C, IsCover E C → (verts M).card ≤ 2 * C.card := by
  refine ⟨isCover_verts hM, fun C hC => ?_⟩
  have := card_le_card_cover hM.1 hC
  have := card_verts_le M
  omega

omit [DecidableEq V] in
theorem exists_two_approx (E : Finset (V × V)) :
    ∃ C, IsCover E C ∧ ∀ C', IsCover E C' → C.card ≤ 2 * C'.card := by
  classical
  obtain ⟨M, hM⟩ := exists_maximal E
  exact ⟨_, two_approx hM⟩

/-- **Greedy matching is a 1/2-approximation.** Every matching is at most twice as large as any
maximal matching (so greedy/online matching is `1/2`-competitive). -/
theorem card_le_two_mul_maximal {E M M' : Finset (V × V)} (hM : IsMaximal E M)
    (hM' : IsMatching E M') : M'.card ≤ 2 * M.card :=
  (card_le_card_cover hM' (isCover_verts hM)).trans (card_verts_le M)

end VertexCoverApprox
