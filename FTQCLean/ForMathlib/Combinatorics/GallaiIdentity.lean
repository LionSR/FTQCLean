/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Gallai's identity for matchings and edge covers

For a finite graph without isolated vertices, **Gallai's identity** (1959) states
`ν(G) + ρ(G) = |V|`, where `ν` is the maximum size of a matching and `ρ` the minimum size of an
edge cover. Edge sets are `Finset (Sym2 V)`.

* From a matching `M`, adding one edge at each unmatched vertex gives an edge cover of size
  `≤ |V| - |M|`.
* From an edge cover `C`, a maximum matching `M ⊆ C` leaves unmatched vertices covered by
  pairwise distinct edges of `C \ M`, so `|V| ≤ |M| + |C|`.

## Main results

* `GallaiIdentity.card_unmatched_add`: `#unmatched + 2 #M = |V|`.
* `GallaiIdentity.exists_edgeCover`, `GallaiIdentity.exists_matching`: the two constructions.
* `GallaiIdentity.gallai`: the identity `ν + ρ = |V|`.
-/

open Finset SimpleGraph

namespace GallaiIdentity

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A matching, as a set of edges: distinct edges share no vertex. -/
def IsMatchingSet (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v ∈ e, v ∉ f

/-- An edge cover: a set of edges meeting every vertex. -/
def IsEdgeCover (C : Finset (Sym2 V)) : Prop :=
  C ⊆ G.edgeFinset ∧ ∀ v, ∃ e ∈ C, v ∈ e

/-- The vertices not covered by a set of edges. -/
def unmatched (M : Finset (Sym2 V)) : Finset V := {v | ∀ e ∈ M, v ∉ e}

variable {G}

omit [DecidableRel G.Adj] in
theorem card_filter_mem_edge {e : Sym2 V} (he : e ∈ G.edgeSet) : #{v | v ∈ e} = 2 := by
  induction e using Sym2.ind with
  | _ a b =>
  have hab : a ≠ b := G.ne_of_adj he
  have : ({v | v ∈ s(a, b)} : Finset V) = {a, b} := by
    ext v
    simp [Sym2.mem_iff]
  rw [this, card_pair hab]

/-- Counting vertices of a matching: `#unmatched + 2 #M = |V|`. -/
theorem card_unmatched_add {M : Finset (Sym2 V)} (hM : IsMatchingSet G M) :
    #(unmatched M) + 2 * #M = Fintype.card V := by
  set P : Finset (V × Sym2 V) := {p ∈ univ ×ˢ M | p.1 ∈ p.2}
  have h1 : #P = 2 * #M := by
    rw [card_filter, sum_product_right]
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he => ?_
    rw [← card_filter_mem_edge (mem_edgeFinset.1 (hM.1 he)), card_filter]
  have h2 : #P = #{v | ∃ e ∈ M, v ∈ e} := by
    rw [card_filter, sum_product, card_filter]
    refine sum_congr rfl fun v _ => ?_
    rw [← card_filter]
    by_cases hv : ∃ e ∈ M, v ∈ e
    · rw [ite_eq_left hv]
      obtain ⟨e, he, hve⟩ := hv
      rw [card_eq_one]
      refine ⟨e, ?_⟩
      ext f
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hf, hvf⟩
        by_contra hfe
        exact hM.2 e he f hf (Ne.symm hfe) v hve hvf
      · rintro rfl
        exact ⟨he, hve⟩
    · rw [ite_eq_right hv, card_eq_zero, filter_eq_empty_iff]
      intro e he hve
      exact hv ⟨e, he, hve⟩
  have h3 : #(unmatched M) + #{v | ∃ e ∈ M, v ∈ e} = Fintype.card V := by
    rw [unmatched, ← card_univ, ← card_union_of_disjoint]
    · congr 1
      ext v
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h : ∃ e ∈ M, v ∈ e
      · exact Or.inr h
      · left
        intro e he hve
        exact h ⟨e, he, hve⟩
    · rw [disjoint_filter]
      intro v _ h ⟨e, he, hve⟩
      exact h e he hve
  omega

omit [DecidableEq V] in
/-- From a matching to an edge cover. -/
theorem exists_edgeCover (hno : ∀ v, ∃ w, G.Adj v w) {M : Finset (Sym2 V)}
    (hM : IsMatchingSet G M) : ∃ C, IsEdgeCover G C ∧ #C + #M ≤ Fintype.card V := by
  classical
  choose f hf using hno
  refine ⟨M ∪ (unmatched M).image (fun u => s(u, f u)), ⟨?_, ?_⟩, ?_⟩
  · intro e he
    rcases mem_union.1 he with he | he
    · exact hM.1 he
    · obtain ⟨u, -, rfl⟩ := mem_image.1 he
      exact mem_edgeFinset.2 (hf u)
  · intro v
    by_cases hv : v ∈ unmatched M
    · exact ⟨s(v, f v), mem_union_right _ (mem_image_of_mem _ hv), Sym2.mem_mk_left _ _⟩
    · simp only [unmatched, mem_filter, mem_univ, true_and, not_forall, not_not] at hv
      obtain ⟨e, he, hve⟩ := hv
      exact ⟨e, mem_union_left _ he, hve⟩
  · have := card_unmatched_add hM
    have h1 := card_union_le M ((unmatched M).image (fun u => s(u, f u)))
    have h2 := card_image_le (s := unmatched M) (f := fun u => s(u, f u))
    omega

omit [DecidableEq V] in
/-- From an edge cover to a matching. -/
theorem exists_matching {C : Finset (Sym2 V)} (hC : IsEdgeCover G C) :
    ∃ M, IsMatchingSet G M ∧ Fintype.card V ≤ #M + #C := by
  classical
  have hne : ({M ∈ C.powerset | IsMatchingSet G M} : Finset _).Nonempty :=
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, empty_subset _, by simp⟩⟩
  obtain ⟨M, hMmem, hMmax⟩ := exists_max_image _ card hne
  rw [mem_filter, mem_powerset] at hMmem
  obtain ⟨hMC, hM⟩ := hMmem
  refine ⟨M, hM, ?_⟩
  choose g hgC hgv using hC.2
  have hsub : (unmatched M).image g ⊆ C \ M := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := mem_image.1 he
    rw [mem_sdiff]
    refine ⟨hgC u, fun hgM => ?_⟩
    simp only [unmatched, mem_filter, mem_univ, true_and] at hu
    exact hu _ hgM (hgv u)
  have hinj : Set.InjOn g (unmatched M) := by
    intro u hu u' hu' h
    by_contra hne'
    simp only [unmatched, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hu'
    have he : g u = s(u, u') := (Sym2.mem_and_mem_iff hne').1 ⟨hgv u, h ▸ hgv u'⟩
    have hgM : g u ∉ M := fun h' => hu _ h' (hgv u)
    have hbig : insert (g u) M ∈ ({M ∈ C.powerset | IsMatchingSet G M} : Finset _) := by
      rw [mem_filter, mem_powerset]
      refine ⟨insert_subset (hgC u) hMC, insert_subset (hC.1 (hgC u)) hM.1, ?_⟩
      intro e₁ h₁ e₂ h₂ hne₁₂ v hv₁ hv₂
      rw [mem_insert] at h₁ h₂
      rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
      · exact hne₁₂ rfl
      · rw [he, Sym2.mem_iff] at hv₁
        rcases hv₁ with rfl | rfl
        · exact hu _ h₂ hv₂
        · exact hu' _ h₂ hv₂
      · rw [he, Sym2.mem_iff] at hv₂
        rcases hv₂ with rfl | rfl
        · exact hu _ h₁ hv₁
        · exact hu' _ h₁ hv₁
      · exact hM.2 e₁ h₁ e₂ h₂ hne₁₂ v hv₁ hv₂
    have := hMmax _ hbig
    rw [card_insert_of_notMem hgM] at this
    omega
  have h1 := card_le_card hsub
  rw [card_image_of_injOn hinj, card_sdiff_of_subset hMC] at h1
  have h2 := card_unmatched_add hM
  have h3 := card_le_card hMC
  omega

omit [DecidableEq V] in
/-- **Gallai's identity**: in a finite graph without isolated vertices, a maximum matching and a
minimum edge cover have sizes summing to the number of vertices. -/
theorem gallai (hno : ∀ v, ∃ w, G.Adj v w) :
    ∃ M C, IsMatchingSet G M ∧ (∀ M', IsMatchingSet G M' → #M' ≤ #M) ∧
      IsEdgeCover G C ∧ (∀ C', IsEdgeCover G C' → #C ≤ #C') ∧ #M + #C = Fintype.card V := by
  classical
  have hneM : ({M ∈ G.edgeFinset.powerset | IsMatchingSet G M} : Finset _).Nonempty :=
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, empty_subset _, by simp⟩⟩
  obtain ⟨M, hMmem, hMmax⟩ := exists_max_image _ card hneM
  rw [mem_filter] at hMmem
  obtain ⟨C₀, hC₀, -⟩ := exists_edgeCover hno hMmem.2
  have hneC : ({C ∈ G.edgeFinset.powerset | IsEdgeCover G C} : Finset _).Nonempty :=
    ⟨C₀, mem_filter.2 ⟨mem_powerset.2 hC₀.1, hC₀⟩⟩
  obtain ⟨C, hCmem, hCmin⟩ := exists_min_image _ card hneC
  rw [mem_filter] at hCmem
  have hMmax' : ∀ M', IsMatchingSet G M' → #M' ≤ #M := fun M' hM' =>
    hMmax M' (mem_filter.2 ⟨mem_powerset.2 hM'.1, hM'⟩)
  have hCmin' : ∀ C', IsEdgeCover G C' → #C ≤ #C' := fun C' hC' =>
    hCmin C' (mem_filter.2 ⟨mem_powerset.2 hC'.1, hC'⟩)
  refine ⟨M, C, hMmem.2, hMmax', hCmem.2, hCmin', ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := exists_edgeCover hno hMmem.2
  obtain ⟨M₂, hM₂, h₂⟩ := exists_matching hCmem.2
  have := hCmin' C₁ hC₁
  have := hMmax' M₂ hM₂
  omega

end GallaiIdentity
