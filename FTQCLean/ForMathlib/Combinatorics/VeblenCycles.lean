/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Veblen's theorem: even graphs decompose into cycles

A finite graph in which every vertex has even degree is an edge-disjoint union of cycles
(Veblen, 1912). We first prove that a graph in which every non-isolated vertex has degree at least
two contains a cycle, by looking at a longest path; then we remove the edges of a cycle, which
keeps all degrees even, and induct on the number of edges.

## Main results

* `VeblenCycles.exists_isCycle`: if every non-isolated vertex has degree `≥ 2` and there is an
  edge, then there is a cycle.
* `VeblenCycles.exists_cycle_decomposition`: **Veblen's theorem**: if all degrees are even, there
  is a list of cycles whose edge lists are pairwise disjoint (the concatenation has no
  duplicates) and which together cover exactly the edges of the graph.
* `VeblenCycles.exists_cycle_decomposition_iff`: the converse also holds.
-/

open Finset SimpleGraph

namespace VeblenCycles

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The degree as the number of incident edges. -/
theorem degree_eq_card_filter (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    H.degree v = #{e ∈ H.edgeFinset | v ∈ e} := by
  rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter]

omit [DecidableEq V] in
/-- A graph in which every non-isolated vertex has degree at least two, and which has an edge,
contains a cycle. -/
theorem exists_isCycle (H : SimpleGraph V) [DecidableRel H.Adj]
    (h2 : ∀ v, H.degree v ≠ 0 → 2 ≤ H.degree v) {u v : V} (huv : H.Adj u v) :
    ∃ (w : V) (c : H.Walk w w), c.IsCycle := by
  classical
  set P : ℕ → Prop := fun n => ∃ (a b : V) (p : H.Walk a b), p.IsPath ∧ p.length = n with hP
  have hP1 : P 1 := ⟨u, v, Walk.cons huv Walk.nil, by simp [huv.ne], rfl⟩
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨u⟩
  have hmax : ∀ (a b : V) (p : H.Walk a b), p.IsPath →
      p.length ≤ Nat.findGreatest P (Fintype.card V) :=
    fun a b p hp => Nat.le_findGreatest hp.length_lt.le ⟨a, b, p, hp, rfl⟩
  obtain ⟨a, b, p, hp, hpl⟩ := Nat.findGreatest_spec (P := P) hcard hP1
  have hL : 1 ≤ Nat.findGreatest P (Fintype.card V) := Nat.le_findGreatest hcard hP1
  cases p with
  | nil => simp at hpl; omega
  | @cons _ x _ hax q =>
    rw [Walk.cons_isPath_iff] at hp
    obtain ⟨hq, haq⟩ := hp
    have hdeg : 2 ≤ H.degree a := h2 a (by
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_pos.2 ⟨x, (mem_neighborFinset _ _ _).2 hax⟩).ne')
    rw [← card_neighborFinset_eq_degree] at hdeg
    obtain ⟨w, hw, hwx⟩ := Finset.exists_mem_ne (by omega : 1 < #(H.neighborFinset a)) x
    rw [mem_neighborFinset] at hw
    have hwq : w ∈ q.support := by
      by_contra hwq
      have hwp : w ∉ (Walk.cons hax q).support := by
        rw [Walk.support_cons, List.mem_cons]
        rintro (rfl | h)
        · exact hw.ne rfl
        · exact hwq h
      have hpath : (Walk.cons hw.symm (Walk.cons hax q)).IsPath :=
        (Walk.IsPath.cons hq haq).cons hwp
      have := hmax _ _ _ hpath
      simp only [Walk.length_cons] at this hpl
      omega
    set r := q.takeUntil w hwq with hr
    have har : a ∉ r.support := fun h => haq (q.support_takeUntil_subset_support hwq h)
    refine ⟨w, Walk.cons hw.symm (Walk.cons hax r), ?_⟩
    rw [Walk.cons_isCycle_iff]
    refine ⟨(hq.takeUntil hwq).cons har, ?_⟩
    rw [Walk.edges_cons, List.mem_cons]
    rintro (h | h)
    · rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hw.ne h1.symm
      · exact hwx h1
    · exact har (r.snd_mem_support_of_mem_edges h)

/-- Removing the edges of a closed trail keeps all degrees even. -/
theorem even_degree_deleteEdges (H : SimpleGraph V) [DecidableRel H.Adj]
    (heven : ∀ v, Even (H.degree v)) {w : V} (c : H.Walk w w) (hc : c.IsTrail)
    [DecidableRel (H.deleteEdges (c.edges.toFinset : Set (Sym2 V))).Adj] (v : V) :
    Even ((H.deleteEdges (c.edges.toFinset : Set (Sym2 V))).degree v) := by
  have hsub : {e ∈ c.edges.toFinset | v ∈ e} ⊆ {e ∈ H.edgeFinset | v ∈ e} := by
    intro e he
    simp only [mem_filter, List.mem_toFinset, mem_edgeFinset] at he ⊢
    exact ⟨c.edges_subset_edgeSet he.1, he.2⟩
  have hcount : #{e ∈ c.edges.toFinset | v ∈ e} = c.edges.countP (fun e => v ∈ e) := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hc.edges_nodup.filter _)]
    congr 1
    ext e
    simp
  have hev : Even (c.edges.countP (fun e => v ∈ e)) :=
    (hc.even_countP_edges_iff v).2 fun h => absurd rfl h
  have hset : {e ∈ (H.deleteEdges (c.edges.toFinset : Set (Sym2 V))).edgeFinset | v ∈ e} =
      {e ∈ H.edgeFinset | v ∈ e} \ {e ∈ c.edges.toFinset | v ∈ e} := by
    ext e
    simp only [edgeFinset_deleteEdges, mem_filter, mem_sdiff, List.mem_toFinset]
    tauto
  have key : (H.deleteEdges (c.edges.toFinset : Set (Sym2 V))).degree v +
      c.edges.countP (fun e => v ∈ e) = H.degree v := by
    rw [degree_eq_card_filter, degree_eq_card_filter, hset, card_sdiff_of_subset hsub, ← hcount]
    have := card_le_card hsub
    omega
  have := heven v
  rw [← key] at this
  exact (Nat.even_add.1 this).2 hev

omit [DecidableEq V] in
/-- The auxiliary statement for Veblen's theorem, by induction on the number of edges. -/
theorem decomposition_aux (n : ℕ) : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
    #H.edgeFinset = n → (∀ v, Even (H.degree v)) →
    ∃ l : List (Σ w : V, H.Walk w w), (∀ c ∈ l, c.2.IsCycle) ∧
      (l.flatMap fun c => c.2.edges).Nodup ∧
      ∀ e, e ∈ H.edgeSet ↔ ∃ c ∈ l, e ∈ c.2.edges := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H _ hn heven
  by_cases hE : H.edgeSet = ∅
  · refine ⟨[], by simp, by simp, fun e => ?_⟩
    simp [hE]
  obtain ⟨e, he⟩ := Set.ne_empty_iff_nonempty.1 hE
  induction e using Sym2.ind with
  | _ u v =>
  have h2 : ∀ v, H.degree v ≠ 0 → 2 ≤ H.degree v := by
    intro v hv
    obtain ⟨k, hk⟩ := heven v
    omega
  obtain ⟨w, c, hc⟩ := exists_isCycle H h2 he
  classical
  have hlt : #(H.deleteEdges (c.edges.toFinset : Set (Sym2 V))).edgeFinset < n := by
    rw [edgeFinset_deleteEdges, ← hn]
    apply card_lt_card
    refine ⟨sdiff_subset, fun hsub => ?_⟩
    have hne : c.edges ≠ [] := by
      intro h
      have := hc.three_le_length
      rw [← Walk.length_edges, h] at this
      simp at this
    obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hne
    have := hsub (mem_edgeFinset.2 (c.edges_subset_edgeSet he₀))
    simp only [mem_sdiff, List.mem_toFinset] at this
    exact this.2 he₀
  set H' := H.deleteEdges (c.edges.toFinset : Set (Sym2 V)) with hH'
  have hle : H' ≤ H := deleteEdges_le _
  obtain ⟨l, hlc, hln, hlcov⟩ := ih _ hlt H' rfl (even_degree_deleteEdges H heven c hc.isTrail)
  refine ⟨⟨w, c⟩ :: l.map (fun d => ⟨d.1, d.2.mapLe hle⟩), ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.mem_map]
    rintro d (rfl | ⟨d', hd', rfl⟩)
    · exact hc
    · exact (hlc d' hd').mapLe hle
  · have hfl : ((l.map (fun d => (⟨d.1, d.2.mapLe hle⟩ : Σ w : V, H.Walk w w))).flatMap
        fun d => d.2.edges) = l.flatMap fun d => d.2.edges := by
      simp [List.flatMap_map]
    rw [List.flatMap_cons, hfl, List.nodup_append]
    refine ⟨hc.edges_nodup, hln, ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [List.mem_flatMap] at hy
    obtain ⟨d, hd, hxd⟩ := hy
    have : x ∈ H'.edgeSet := (hlcov x).2 ⟨d, hd, hxd⟩
    rw [hH', edgeSet_deleteEdges] at this
    exact this.2 (by simpa using hx)
  · intro x
    simp only [List.mem_cons, List.mem_map, exists_eq_or_imp, exists_exists_and_eq_and,
      Walk.edges_mapLe_eq_edges]
    constructor
    · intro hx
      by_cases hxc : x ∈ c.edges
      · exact Or.inl hxc
      · right
        refine (hlcov x).1 ?_
        rw [hH', edgeSet_deleteEdges]
        exact ⟨hx, by simpa using hxc⟩
    · rintro (hx | hx)
      · exact c.edges_subset_edgeSet hx
      · exact edgeSet_mono hle ((hlcov x).2 hx)

omit [DecidableEq V] in
/-- **Veblen's theorem**: a finite graph in which every vertex has even degree is the
edge-disjoint union of cycles. -/
theorem exists_cycle_decomposition (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : ∀ v, Even (G.degree v)) :
    ∃ l : List (Σ w : V, G.Walk w w), (∀ c ∈ l, c.2.IsCycle) ∧
      (l.flatMap fun c => c.2.edges).Nodup ∧
      ∀ e, e ∈ G.edgeSet ↔ ∃ c ∈ l, e ∈ c.2.edges :=
  decomposition_aux _ G rfl heven

omit [DecidableEq V] in
/-- **Veblen's theorem** (iff form): all degrees are even iff the edges decompose into
edge-disjoint cycles. -/
theorem exists_cycle_decomposition_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ v, Even (G.degree v)) ↔
      ∃ l : List (Σ w : V, G.Walk w w), (∀ c ∈ l, c.2.IsCycle) ∧
        (l.flatMap fun c => c.2.edges).Nodup ∧
        ∀ e, e ∈ G.edgeSet ↔ ∃ c ∈ l, e ∈ c.2.edges := by
  classical
  refine ⟨exists_cycle_decomposition G, ?_⟩
  rintro ⟨l, hlc, hln, hcov⟩ v
  have hfilter : {e ∈ G.edgeFinset | v ∈ e} =
      ((l.flatMap fun c => c.2.edges).filter (fun e => v ∈ e)).toFinset := by
    ext e
    simp only [mem_filter, mem_edgeFinset, hcov, List.mem_toFinset, List.mem_filter,
      List.mem_flatMap, decide_eq_true_eq]
  rw [degree_eq_card_filter, hfilter, List.toFinset_card_of_nodup (hln.filter _),
    ← List.countP_eq_length_filter, List.countP_flatMap]
  have hall : ∀ c ∈ l, Even (c.2.edges.countP fun e => v ∈ e) := fun c hc =>
    ((hlc c hc).isTrail.even_countP_edges_iff v).2 fun h => absurd rfl h
  clear hcov hln hfilter hlc
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hall d List.mem_cons_self).add (ih fun c hc => hall c (List.mem_cons_of_mem _ hc))

end VeblenCycles
