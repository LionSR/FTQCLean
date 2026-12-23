/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.EulerTrail
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Eulerian orientations and Petersen's 2-factor theorem

* `TwoFactor.exists_balanced_orientation` : a finite graph with all degrees even has an
  *Eulerian orientation*, in which every vertex has in-degree equal to out-degree. The proof
  repeatedly takes a longest trail that avoids the edges already oriented. It is closed
  (`EulerTrail.end_eq_of_longest`), so orienting it along its darts keeps the orientation
  balanced: `count_fst_eq_count_snd`.
* `TwoFactor.exists_perm` : an orientation with all in- and out-degrees equal to `k > 0`
  contains a permutation `σ` with `v → σ v` for all `v`. This is Hall's theorem; the Hall
  condition comes from double counting (`card_mul_le_card_mul`).
* `TwoFactor.petersen` : **Petersen's 2-factor theorem**. Every `2k`-regular finite graph with
  `k > 0` has a spanning subgraph in which every vertex has exactly two neighbours.

Orientations are finsets `D` of ordered pairs (`TwoFactor.IsOrientation`).

## References

* J. Petersen, *Die Theorie der regulären graphs*, Acta Math. 15 (1891), 193–220.
* R. Diestel, *Graph Theory*, 5th ed., Corollary 2.1.5.
-/

open Finset SimpleGraph Walk

namespace TwoFactor

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Out-degree of `v` in a set of directed pairs. -/
def outdeg (D : Finset (V × V)) (v : V) : ℕ := #{w | (v, w) ∈ D}

/-- In-degree of `v` in a set of directed pairs. -/
def indeg (D : Finset (V × V)) (v : V) : ℕ := #{w | (w, v) ∈ D}

/-- `D` orients exactly the edges in `S`, each in one direction. -/
structure IsOrientation (G : SimpleGraph V) (S : Finset (Sym2 V)) (D : Finset (V × V)) :
    Prop where
  adj : ∀ p ∈ D, G.Adj p.1 p.2
  mem : ∀ p ∈ D, s(p.1, p.2) ∈ S
  cover : ∀ e ∈ S, ∃ p ∈ D, s(p.1, p.2) = e
  antisymm : ∀ p ∈ D, p.swap ∉ D

/-- The directed pairs traversed by a walk. -/
def dartSet {x y : V} (q : G.Walk x y) : Finset (V × V) := (q.darts.map (·.toProd)).toFinset

omit [Fintype V] [DecidableRel G.Adj] in
lemma mem_dartSet {x y : V} {q : G.Walk x y} {p : V × V} :
    p ∈ dartSet q ↔ ∃ d ∈ q.darts, d.toProd = p := by
  simp [dartSet]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma darts_nodup {x y : V} {q : G.Walk x y} (hq : q.IsTrail) : q.darts.Nodup := by
  have := hq.edges_nodup
  rw [edges] at this
  exact this.of_map _

omit [DecidableRel G.Adj] in
lemma card_out_toFinset {L : List (V × V)} (hL : L.Nodup) (v : V) :
    #{w | (v, w) ∈ L.toFinset} = (L.map Prod.fst).count v := by
  classical
  have hset : ({w | (v, w) ∈ L.toFinset} : Finset V) =
      ((L.filter (fun p => p.1 = v)).map Prod.snd).toFinset := by
    ext w
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_map,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨(v, w), ⟨h, rfl⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨h, rfl⟩, rfl⟩
      exact h
  have hnd : ((L.filter (fun p => p.1 = v)).map Prod.snd).Nodup := by
    refine (hL.filter _).map_on ?_
    intro p hp p' hp' h
    simp only [List.mem_filter, decide_eq_true_eq] at hp hp'
    exact Prod.ext (hp.2.trans hp'.2.symm) h
  rw [hset, List.toFinset_card_of_nodup hnd, List.length_map, ← List.countP_eq_length_filter,
    List.count, List.countP_map]
  congr 1

omit [DecidableRel G.Adj] in
lemma card_in_toFinset {L : List (V × V)} (hL : L.Nodup) (v : V) :
    #{w | (w, v) ∈ L.toFinset} = (L.map Prod.snd).count v := by
  classical
  have h := card_out_toFinset (hL.map Prod.swap_injective) v
  rw [List.map_map] at h
  convert h using 2
  · ext w
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_map]
    constructor
    · intro h'
      exact ⟨(w, v), h', rfl⟩
    · rintro ⟨⟨a, b⟩, h', he⟩
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact h'
  · rfl

omit [DecidableRel G.Adj] in
lemma outdeg_dartSet {x y : V} {q : G.Walk x y} (hq : q.IsTrail) (v : V) :
    outdeg (dartSet q) v = (q.darts.map (·.fst)).count v := by
  rw [outdeg, dartSet, card_out_toFinset ((darts_nodup hq).map Dart.toProd_injective),
    List.map_map]
  rfl

omit [DecidableRel G.Adj] in
lemma indeg_dartSet {x y : V} {q : G.Walk x y} (hq : q.IsTrail) (v : V) :
    indeg (dartSet q) v = (q.darts.map (·.snd)).count v := by
  rw [indeg, dartSet, card_in_toFinset ((darts_nodup hq).map Dart.toProd_injective),
    List.map_map]
  rfl

omit [Fintype V] [DecidableRel G.Adj] in
lemma count_fst_eq_count_snd {x : V} (q : G.Walk x x) (v : V) :
    (q.darts.map (·.fst)).count v = (q.darts.map (·.snd)).count v := by
  have h1 := congrArg (List.count v) (map_fst_darts_append q)
  have h2 := congrArg (List.count v) (cons_map_snd_darts q)
  by_cases hxv : x = v
  · subst hxv
    simp [List.count_append] at h1 h2
    omega
  · simp [List.count_append, hxv] at h1 h2
    omega

omit [Fintype V] [DecidableRel G.Adj] in
lemma countP_eq_card {x y : V} {q : G.Walk x y} (hq : q.IsTrail) (z : V) :
    q.edges.countP (fun e => z ∈ e) = #(hq.edgesFinset.filter (z ∈ ·)) := by
  rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter]
  simp [Finset.card_def]

/-- One step: orient a closed trail avoiding the already-oriented edges `S`. -/
theorem exists_balanced_aux (hG : ∀ v, Even (G.degree v)) :
    ∀ n, ∀ S : Finset (Sym2 V), (∀ e ∈ S, e ∈ G.edgeSet) → #(G.edgeFinset \ S) = n →
      (∀ z, Even (EulerTrail.sdeg S z)) → ∀ D, IsOrientation G S D →
      (∀ v, outdeg D v = indeg D v) →
      ∃ D', IsOrientation G G.edgeFinset D' ∧ ∀ v, outdeg D' v = indeg D' v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hSG hn hSe D hD hbal
  by_cases hfull : G.edgeFinset \ S = ∅
  · have hS : S = G.edgeFinset := by
      ext e
      constructor
      · intro he
        exact mem_edgeFinset.2 (hSG e he)
      · intro he
        by_contra h
        have : e ∈ G.edgeFinset \ S := mem_sdiff.2 ⟨he, h⟩
        rw [hfull] at this
        exact notMem_empty _ this
    exact ⟨D, hS ▸ hD, hbal⟩
  obtain ⟨e, he⟩ := ne_empty_iff_nonempty.1 hfull
  rw [mem_sdiff, mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ x y =>
  have hxy : G.Adj x y := he.1
  obtain ⟨b, q, hq, hav, hmax⟩ := EulerTrail.exists_longest (G := G) S x
  have hbx : b = x := EulerTrail.end_eq_of_longest hSG
    (fun z => Nat.even_add.2 (iff_of_true (hG z) (hSe z))) hq hav hmax
  subst hbx
  have hlen : 1 ≤ q.length := by
    have h1 := hmax y (cons hxy nil) (by simp) (by
      intro e' he'
      simp only [edges_cons, edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he'
      exact he' ▸ he.2)
    simpa using h1
  set S' := S ∪ hq.edgesFinset
  have hdisjS : Disjoint S hq.edgesFinset := by
    rw [Finset.disjoint_right]
    intro e' he' he'S
    exact hav e' (by simpa using he') he'S
  have hDdisj : Disjoint D (dartSet q) := by
    rw [Finset.disjoint_left]
    intro p hpD hpq
    obtain ⟨d, hd, rfl⟩ := mem_dartSet.1 hpq
    exact hav d.edge (List.mem_map_of_mem hd) (hD.mem _ hpD)
  have hqne : q.edges ≠ [] := by
    intro h
    have h0 : q.edges.length = q.length := length_edges q
    rw [h, List.length_nil] at h0
    omega
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hqne
  refine ih #(G.edgeFinset \ S') ?_ S' ?_ rfl ?_ (D ∪ dartSet q) ?_ ?_
  · rw [← hn]
    apply card_lt_card
    refine ⟨sdiff_subset_sdiff subset_rfl subset_union_left, fun h => ?_⟩
    have h1 : e₀ ∈ G.edgeFinset \ S := mem_sdiff.2 ⟨mem_edgeFinset.2 (q.edges_subset_edgeSet he₀),
      fun hS => hav e₀ he₀ hS⟩
    have h2 := h h1
    rw [mem_sdiff, mem_union] at h2
    exact h2.2 (Or.inr (by simpa using he₀))
  · intro e' he'
    rcases mem_union.1 he' with h | h
    · exact hSG e' h
    · exact q.edges_subset_edgeSet (by simpa using h)
  · intro z
    have hsd : EulerTrail.sdeg S' z = EulerTrail.sdeg S z + #(hq.edgesFinset.filter (z ∈ ·)) := by
      rw [EulerTrail.sdeg, EulerTrail.sdeg, filter_union, card_union_of_disjoint
        (disjoint_filter_filter hdisjS)]
    rw [hsd, ← countP_eq_card hq]
    refine Nat.even_add.2 (iff_of_true (hSe z) ?_)
    rw [hq.even_countP_edges_iff]
    intro h
    exact absurd rfl h
  · refine ⟨fun p hp => ?_, fun p hp => ?_, fun e' he' => ?_, fun p hp hsw => ?_⟩
    · rcases mem_union.1 hp with h | h
      · exact hD.adj p h
      · obtain ⟨d, -, rfl⟩ := mem_dartSet.1 h
        exact d.adj
    · rcases mem_union.1 hp with h | h
      · exact mem_union_left _ (hD.mem p h)
      · obtain ⟨d, hd, rfl⟩ := mem_dartSet.1 h
        have hde : d.edge ∈ q.edges := List.mem_map_of_mem hd
        exact mem_union_right _ (show s(d.toProd.1, d.toProd.2) ∈ hq.edgesFinset from by
          change d.edge ∈ q.edges; exact hde)
    · rcases mem_union.1 he' with h | h
      · obtain ⟨p, hp, rfl⟩ := hD.cover e' h
        exact ⟨p, mem_union_left _ hp, rfl⟩
      · have h' : e' ∈ q.edges := by simpa using h
        rw [edges, List.mem_map] at h'
        obtain ⟨d, hd, rfl⟩ := h'
        exact ⟨d.toProd, mem_union_right _ (mem_dartSet.2 ⟨d, hd, rfl⟩), rfl⟩
    · rcases mem_union.1 hp with h | h <;> rcases mem_union.1 hsw with h' | h'
      · exact hD.antisymm p h h'
      · obtain ⟨d, hd, hdp⟩ := mem_dartSet.1 h'
        refine hav d.edge (List.mem_map_of_mem hd) ?_
        rw [Dart.edge, hdp]
        simpa [Sym2.eq_swap] using hD.mem p h
      · obtain ⟨d, hd, rfl⟩ := mem_dartSet.1 h
        refine hav d.edge (List.mem_map_of_mem hd) ?_
        have := hD.mem _ h'
        rw [Dart.edge]
        simpa [Sym2.eq_swap] using this
      · obtain ⟨d, hd, rfl⟩ := mem_dartSet.1 h
        obtain ⟨d', hd', hdd'⟩ := mem_dartSet.1 h'
        have hedge : d'.edge = d.edge := by
          rw [Dart.edge, Dart.edge, hdd']
          exact Sym2.eq_swap
        have hnd : (q.darts.map Dart.edge).Nodup := hq.edges_nodup
        have := List.inj_on_of_nodup_map hnd hd' hd hedge
        subst this
        have h12 : d'.toProd.1 = d'.toProd.2 := by
          have := congrArg Prod.fst hdd'
          simp at this
        exact d'.adj.ne h12
  · intro v
    simp only [outdeg, indeg, mem_union, filter_or]
    rw [card_union_of_disjoint, card_union_of_disjoint]
    · have h1 := outdeg_dartSet hq v
      have h2 := indeg_dartSet hq v
      have h3 := count_fst_eq_count_snd q v
      rw [outdeg] at h1
      rw [indeg] at h2
      rw [h1, h2, h3]
      have := hbal v
      rw [outdeg, indeg] at this
      rw [this]
    · rw [Finset.disjoint_left]
      intro w hw hw'
      simp only [mem_filter, mem_univ, true_and] at hw hw'
      exact Finset.disjoint_left.1 hDdisj hw hw'
    · rw [Finset.disjoint_left]
      intro w hw hw'
      simp only [mem_filter, mem_univ, true_and] at hw hw'
      exact Finset.disjoint_left.1 hDdisj hw hw'

/-- **Eulerian orientations**: a finite graph with all degrees even can be oriented so that
every vertex has equal in- and out-degree. -/
theorem exists_balanced_orientation (hG : ∀ v, Even (G.degree v)) :
    ∃ D, IsOrientation G G.edgeFinset D ∧ ∀ v, outdeg D v = indeg D v :=
  exists_balanced_aux hG _ ∅ (by simp) rfl (fun z => by simp [EulerTrail.sdeg]) ∅
    ⟨by simp, by simp, by simp, by simp⟩ (fun v => by simp [outdeg, indeg])

/-- For an orientation of all edges, out-degree plus in-degree is the degree. -/
theorem outdeg_add_indeg {D : Finset (V × V)} (hD : IsOrientation G G.edgeFinset D) (v : V) :
    outdeg D v + indeg D v = G.degree v := by
  rw [outdeg, indeg, ← card_union_of_disjoint, ← card_neighborFinset_eq_degree]
  · congr 1
    ext w
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_neighborFinset]
    constructor
    · rintro (h | h)
      · exact hD.adj _ h
      · exact (hD.adj _ h).symm
    · intro h
      obtain ⟨p, hp, hpe⟩ := hD.cover s(v, w) (mem_edgeFinset.2 h)
      rcases Sym2.eq_iff.1 hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        rw [← h1, ← h2]
        exact hp
      · right
        rw [← h1, ← h2]
        exact hp
  · rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [mem_filter, mem_univ, true_and] at hw hw'
    exact hD.antisymm _ hw hw'

/-- **Hall step**: a `k`-in, `k`-out orientation (`k > 0`) contains a permutation. -/
theorem exists_perm {D : Finset (V × V)} {k : ℕ} (hk : 0 < k) (hout : ∀ v, outdeg D v = k)
    (hin : ∀ v, indeg D v = k) : ∃ σ : Equiv.Perm V, ∀ v, (v, σ v) ∈ D := by
  let t : V → Finset V := fun v => {w | (v, w) ∈ D}
  have hall : ∀ s : Finset V, #s ≤ #(s.biUnion t) := by
    intro s
    have h := card_mul_le_card_mul (r := fun u w => (u, w) ∈ D) (s := s) (t := s.biUnion t)
      (m := k) (n := k) (fun a ha => ?_) (fun b _ => ?_)
    · exact Nat.le_of_mul_le_mul_right h hk
    · rw [← hout a]
      apply card_le_card
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      rw [bipartiteAbove, mem_filter, mem_biUnion]
      exact ⟨⟨a, ha, by simpa [t] using hw⟩, hw⟩
    · rw [← hin b]
      apply card_le_card
      intro u hu
      rw [bipartiteBelow, mem_filter] at hu
      simpa using hu.2
  obtain ⟨f, hf, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), fun v => ?_⟩
  have := hft v
  simpa [t] using this

omit [DecidableEq V] in
/-- **Petersen's 2-factor theorem**, permutation form: a `2k`-regular finite graph (`k > 0`)
has a permutation `σ` moving every vertex to a neighbour with no 2-cycles. The edges
`{v, σ v}` then form a spanning 2-regular subgraph. -/
theorem exists_perm_of_isRegularOfDegree {k : ℕ} (hk : 0 < k)
    (hG : G.IsRegularOfDegree (2 * k)) :
    ∃ σ : Equiv.Perm V, ∀ v, G.Adj v (σ v) ∧ σ (σ v) ≠ v := by
  classical
  have hev : ∀ v, Even (G.degree v) := fun v => by rw [hG v]; exact even_two_mul k
  obtain ⟨D, hD, hbal⟩ := exists_balanced_orientation hev
  have hout : ∀ v, outdeg D v = k := by
    intro v
    have h1 := outdeg_add_indeg hD v
    rw [hG v, ← hbal v] at h1
    omega
  have hin : ∀ v, indeg D v = k := fun v => (hbal v) ▸ hout v
  obtain ⟨σ, hσ⟩ := exists_perm hk hout hin
  refine ⟨σ, fun v => ⟨hD.adj _ (hσ v), fun h => ?_⟩⟩
  have h1 := hσ (σ v)
  rw [h] at h1
  exact hD.antisymm _ (hσ v) h1

/-- The 2-factor determined by a permutation. -/
def twoFactor (σ : Equiv.Perm V) : SimpleGraph V := SimpleGraph.fromRel fun u v => σ u = v

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma twoFactor_le {σ : Equiv.Perm V} (h : ∀ v, G.Adj v (σ v)) : twoFactor σ ≤ G := by
  intro u v huv
  rcases huv.2 with rfl | rfl
  · exact h u
  · exact (h v).symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma neighborSet_twoFactor {σ : Equiv.Perm V} (h : ∀ v, G.Adj v (σ v)) (v : V) :
    (twoFactor σ).neighborSet v = {σ v, σ.symm v} := by
  ext w
  simp only [mem_neighborSet, twoFactor, fromRel_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h' | h'⟩
    · exact Or.inl h'.symm
    · right
      rw [← h']
      simp
  · rintro (rfl | rfl)
    · exact ⟨(h v).ne, Or.inl rfl⟩
    · refine ⟨fun hv => ?_, Or.inr (by simp)⟩
      have := (h v).ne
      apply this
      conv_rhs => rw [hv]
      simp

omit [DecidableEq V] in
/-- **Petersen's 2-factor theorem** (1891): every `2k`-regular finite graph with `k > 0` has a
2-factor, i.e. a spanning subgraph in which every vertex has exactly two neighbours. -/
theorem petersen {k : ℕ} (hk : 0 < k) (hG : G.IsRegularOfDegree (2 * k)) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ v, (H.neighborSet v).ncard = 2 := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_of_isRegularOfDegree hk hG
  refine ⟨twoFactor σ, twoFactor_le fun v => (hσ v).1, fun v => ?_⟩
  rw [neighborSet_twoFactor (fun v => (hσ v).1), Set.ncard_pair]
  intro h
  apply (hσ v).2
  conv_rhs => rw [← σ.apply_symm_apply v]
  rw [h]

end TwoFactor
