/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.ClusterAutomaton
import FTQCLean.FT.Decoding.UnionFind.DoublingWitness

/-!
# Short paths to the active clusters of a stage

An automaton cannot carry out the rounds of a stage of
`FTQCLean/Binary/UnionFind/DoublingGrowth.lean` one by one, as in each round the clusters that were
met would have to be told that they are hot now. It sends one wave instead, which computes for each
vertex the least number of edges not grown at the beginning of the stage on a path to an active
cluster. This file relates the two descriptions.

`Reach ends X k c v a` says that there is a path from `v` to `a` with at most `k` edges, at most `c`
of them outside `X`.

* `hot_of_reach`: a path with `c ≤ i` edges outside `X` makes `v` hot after `i` rounds.
* `exists_reach`: if `v` is hot after `i` rounds, there is such a path with `c ≤ i` and at most
  `|V|` edges; and if it has more than `R ≥ 1` edges, there is a dense connected set of more than
  `R` edges.
-/

open Finset Peeling

namespace UnionFind.Doubling

open ClusterAutomaton

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O] {σ : V → F2} {ε : Finset E}

/-- There is a path from `v` to `a` with at most `k` edges, at most `c` of them outside `X`. -/
inductive Reach (ends : E → V × V) (X : Finset E) : ℕ → ℕ → V → V → Prop
  | nil {k c : ℕ} {a : V} : Reach ends X k c a a
  | step {k c : ℕ} {h : E × Bool} {a : V} : Reach ends X k c (endOf ends (mirror h)) a →
      Reach ends X (k + 1) (c + if h.1 ∈ X then 0 else 1) (endOf ends h) a

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem Reach.mono {X : Finset E} {k k' c c' : ℕ} {v a : V} (h : Reach ends X k c v a)
    (hk : k ≤ k') (hc : c ≤ c') : Reach ends X k' c' v a := by
  induction h generalizing k' c' with
  | nil => exact .nil
  | @step k c g a _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by omega⟩
    have h1 := Reach.step (h := g) (ih (k' := m) (c' := c' - if g.1 ∈ X then 0 else 1)
      (by omega) (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at h1

omit [DecidableEq V] [DecidablePred O] in
/-- A path with at most `i` new edges makes a vertex hot after `i` rounds. -/
theorem hot_of_reach {j k c : ℕ} {v a : V}
    (ha : IsActive O σ (cluster ends (grown ends O σ ε (start j)) a))
    (h : Reach ends (grown ends O σ ε (start j)) k c v a) {i : ℕ} (hc : c ≤ i) (hi : i ≤ 2 ^ j) :
    Hot ends O σ (grown ends O σ ε (start j)) (grown ends O σ ε (start j + i)) v := by
  induction h generalizing i with
  | nil => exact ⟨_, self_mem_cluster _ _, ha⟩
  | @step k c g a _ ih =>
    split_ifs at hc with hg
    · refine (ih ha (by omega) hi).congr (mem_cluster.2 ?_)
      exact endOf_reachable (grown_mono (Nat.le_add_right _ _) hg)
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      have h1 := ih ha (i := m) (by omega) (by omega)
      have h2 : Hot ends O σ (base ends O σ ε (start j + m)) (grown ends O σ ε (start j + m))
          (endOf ends (mirror g)) := by rw [base_eq j (by omega)]; exact h1
      have h3 : g.1 ∈ grown ends O σ ε (start j + m + 1) := by
        simp only [grown_succ, expand, mem_union, mem_filter, mem_univ, true_and]
        right
        obtain ⟨e, b⟩ := g
        cases b
        · exact Or.inr h2
        · exact Or.inl h2
      obtain ⟨b, hb, hact⟩ := h1
      have h4 : Hot ends O σ (grown ends O σ ε (start j)) (grown ends O σ ε (start j + m + 1))
          (endOf ends (mirror g)) := ⟨b, cluster_mono (grown_mono (Nat.le_succ _)) _ hb, hact⟩
      exact h4.congr (mem_cluster.2 (endOf_reachable h3))

omit [DecidableEq V] [DecidablePred O] in
/-- A cluster that is not hot has not changed during the stage. -/
theorem mem_of_cold {j i : ℕ} (hi : i ≤ 2 ^ j) {v : V}
    (hcold : ¬ Hot ends O σ (grown ends O σ ε (start j)) (grown ends O σ ε (start j + i)) v)
    {g : E × Bool} (hg : g.1 ∈ grown ends O σ ε (start j + i))
    (hv : endOf ends g ∈ cluster ends (grown ends O σ ε (start j + i)) v) :
    g.1 ∈ grown ends O σ ε (start j) := by
  by_contra h0
  -- the round in which the edge was grown
  obtain ⟨m, hm, h1, h2⟩ : ∃ m < i, g.1 ∈ grown ends O σ ε (start j + m + 1) ∧
      g.1 ∉ grown ends O σ ε (start j + m) := by
    clear hcold hv
    induction i with
    | zero => exact absurd hg h0
    | succ i ih =>
      by_cases h : g.1 ∈ grown ends O σ ε (start j + i)
      · obtain ⟨m, hm, h'⟩ := ih (by omega) h
        exact ⟨m, by omega, h'⟩
      · exact ⟨i, Nat.lt_succ_self i, hg, h⟩
  have h3 := hot_of_new h1 h2
  rw [base_eq j (by omega)] at h3
  have hle : grown ends O σ ε (start j + m) ⊆ grown ends O σ ε (start j + i) :=
    grown_mono (by omega)
  have key : ∀ u, u = endOf ends g ∨ u = endOf ends (mirror g) →
      Hot ends O σ (grown ends O σ ε (start j)) (grown ends O σ ε (start j + m)) u → False := by
    rintro u hu ⟨b, hb, hact⟩
    refine hcold (Hot.congr (u := u) ?_ ⟨b, cluster_mono hle _ hb, hact⟩)
    rcases hu with rfl | rfl
    · exact hv
    · rw [mem_cluster] at hv ⊢
      exact hv.trans (endOf_reachable hg)
  obtain ⟨e, b⟩ := g
  cases b
  · exact h3.elim (key _ (Or.inl rfl)) (key _ (Or.inr rfl))
  · exact h3.elim (key _ (Or.inr rfl)) (key _ (Or.inl rfl))

omit [DecidableEq V] [Fintype E] in
/-- A path inside a set `S` of edges, with at most `#S` edges, fewer than `|V|`, and at most
`#(S \ X)` edges outside `X`. -/
theorem reach_of_reachable {S X : Finset E} {x a : V}
    (h : (LabelledCycles.graph ends S).Reachable x a) :
    Reach ends X (min #S (Fintype.card V)) (min #(S \ X) (Fintype.card V - 1)) x a := by
  classical
  obtain ⟨w⟩ := h
  -- a path uses every edge at most once
  have key : ∀ {x a : V} (w : (LabelledCycles.graph ends S).Walk x a), w.IsPath →
      ∃ A ⊆ S, #A = w.length ∧ (∀ e ∈ A, LabelledCycles.footprint ends e ∈ w.edges) ∧
        Reach ends X w.length #(A \ X) x a := by
    intro x a w hw
    induction w with
    | nil => exact ⟨∅, empty_subset _, rfl, by simp, .nil⟩
    | @cons x y a hadj w ih =>
      obtain ⟨hw', hx⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).1 hw
      obtain ⟨A, hAS, hcard, hAe, hr⟩ := ih hw'
      obtain ⟨g, hg, h1, h2⟩ := exists_half_of_adj hadj.symm
      have hfoot : LabelledCycles.footprint ends g.1 = s(x, y) := by
        obtain ⟨e, b⟩ := g
        cases b
        · rw [← h1, ← h2]; rfl
        · rw [← h1, ← h2]; exact Sym2.eq_swap
      have hgA : g.1 ∉ A := fun h => hx (by
        have h3 := hAe _ h
        rw [hfoot] at h3
        exact w.fst_mem_support_of_mem_edges h3)
      refine ⟨insert g.1 A, insert_subset hg hAS, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hgA, hcard, SimpleGraph.Walk.length_cons]
      · intro e he
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
        rcases mem_insert.1 he with rfl | he
        · exact Or.inl hfoot
        · exact Or.inr (hAe e he)
      · have h3 : #(insert g.1 A \ X) = #(A \ X) + if g.1 ∈ X then 0 else 1 := by
          split_ifs with hX
          · rw [insert_sdiff_of_mem _ hX, add_zero]
          · rw [insert_sdiff_of_notMem _ hX,
              card_insert_of_notMem fun h => hgA (mem_sdiff.1 h).1]
        rw [h3, SimpleGraph.Walk.length_cons]
        subst h1 h2
        exact .step hr
  obtain ⟨A, hAS, hcard, -, hr⟩ := key w.toPath.val w.toPath.property
  have h1 := w.toPath.property.length_lt
  have h2 := card_le_card hAS
  have h3 := card_le_card (sdiff_subset_sdiff hAS (Subset.refl X))
  have h4 := card_le_card (sdiff_subset (s := A) (t := X))
  exact hr.mono (by omega) (by omega)

omit [DecidableEq E] [Fintype V] in
/-- The support of a vector with boundary `{x, a}` joins `x` and `a`. -/
theorem reachable_of_mark [Finite V] (hO : ∀ v, ¬ O v) {p : E → F2} {x a : V}
    (hrel : relBd ends O p = EndpointPairing.mark x a) :
    (LabelledCycles.graph ends (univ.filter (p · ≠ 0))).Reachable x a := by
  classical
  have := Fintype.ofFinite V
  by_contra h
  have h1 := components_of_realisable (ends := ends) (O := O) (X := univ.filter (p · ≠ 0)) (z := p)
    (fun e he => by simpa using he) x fun w _ => hO w
  rw [hrel, sum_mark, ite_eq_left (mem_filter.2 ⟨mem_univ _, .refl _⟩),
    ite_eq_right fun h' => h (mem_filter.1 h').2] at h1
  exact one_ne_zero ((add_zero _).symm.trans h1)

/-- **The path of the growth forest from a hot vertex to an active cluster** has at most `i` new
edges, if the vertex is hot after `i` rounds. -/
theorem exists_forest_path (hO : ∀ v, ¬ O v) {F : Finset E}
    (hs : ∀ t, Spans ends O (grown ends O σ ε t) (F ∩ grown ends O σ ε t)) {j i : ℕ}
    (hi : i ≤ 2 ^ j) {v : V}
    (hv : Hot ends O σ (grown ends O σ ε (start j)) (grown ends O σ ε (start j + i)) v) :
    ∃ a, IsActive O σ (cluster ends (grown ends O σ ε (start j)) a) ∧
      ∃ p ∈ supp (F ∩ grown ends O σ ε (start j + i)),
        relBd ends O p = EndpointPairing.mark v a ∧
          #(univ.filter (p · ≠ 0) \ grown ends O σ ε (start j)) ≤ i := by
  classical
  have hpath : ∀ t x y, y ∈ cluster ends (grown ends O σ ε t) x →
      ∃ q ∈ supp (F ∩ grown ends O σ ε t), relBd ends O q = EndpointPairing.mark x y :=
    fun t x y hy => exists_path hs (fun w _ => hO w) (self_mem_cluster _ x) hy
  have hold : ∀ q ∈ supp (F ∩ grown ends O σ ε (start j)),
      univ.filter (q · ≠ 0) \ grown ends O σ ε (start j) = ∅ := fun q hq => by
    rw [sdiff_eq_empty_iff_subset]
    intro e he
    by_contra h
    exact (mem_filter.1 he).2 (hq e fun h' => h (mem_inter.1 h').2)
  induction i generalizing v with
  | zero =>
    obtain ⟨a, ha, hact⟩ := hv
    obtain ⟨q, hq, hrel⟩ := hpath _ v a ha
    exact ⟨a, hact, q, hq, hrel, by rw [hold q hq]; simp⟩
  | succ i ih =>
    have hsub : F ∩ grown ends O σ ε (start j + i) ⊆ F ∩ grown ends O σ ε (start j + (i + 1)) :=
      inter_subset_inter_left (grown_mono (by omega))
    by_cases hhot : Hot ends O σ (grown ends O σ ε (start j)) (grown ends O σ ε (start j + i)) v
    · obtain ⟨a, hact, p, hp, hrel, hcard⟩ := ih (by omega) hhot
      exact ⟨a, hact, p, supp_mono hsub hp, hrel, hcard.trans (Nat.le_succ i)⟩
    -- the path leaves the cold cluster of `v` by a new edge
    obtain ⟨a₀, ha₀, hact₀⟩ := hv
    obtain ⟨q, hq, hrel⟩ := hpath _ v a₀ ha₀
    set N := cluster ends (grown ends O σ ε (start j + i)) v with hN
    have ha₀N : a₀ ∉ N := fun h => hhot ⟨a₀, h, hact₀⟩
    have h1 := sum_relBd_eq (ends := ends) (O := O) (N := N) (fun w _ => hO w) q
    rw [hrel, sum_mark, ite_eq_left (self_mem_cluster _ v), ite_eq_right ha₀N, add_zero] at h1
    obtain ⟨e, he, hqe⟩ := exists_ne_zero_of_sum_ne_zero (h1.symm.trans_ne one_ne_zero)
    have hcr := (mem_filter.1 he).2
    have heF : e ∈ F ∩ grown ends O σ ε (start j + (i + 1)) := by
      by_contra h; exact hqe (hq e h)
    have henew : e ∉ grown ends O σ ε (start j + i) := fun h => not_crosses_of_mem h v hcr
    -- the half-edge whose vertex lies in the cold cluster
    obtain ⟨g, rfl, hgN⟩ : ∃ g : E × Bool, g.1 = e ∧ endOf ends g ∈ N := by
      unfold Crosses at hcr
      by_cases h : (ends e).1 ∈ N
      · exact ⟨(e, false), rfl, h⟩
      · exact ⟨(e, true), rfl, by
          by_contra h'
          exact hcr (iff_of_false h h')⟩
    have hgcold : ¬ Hot ends O σ (grown ends O σ ε (start j)) (grown ends O σ ε (start j + i))
        (endOf ends g) := fun h => hhot (h.congr hgN)
    have hghot : Hot ends O σ (grown ends O σ ε (start j)) (grown ends O σ ε (start j + i))
        (endOf ends (mirror g)) := by
      have h3 := hot_of_new (t := start j + i) (mem_inter.1 heF).2 henew
      rw [base_eq j (by omega)] at h3
      obtain ⟨e, b⟩ := g
      cases b
      · exact h3.resolve_left hgcold
      · exact h3.resolve_right hgcold
    obtain ⟨a, hact, p, hp, hprel, hcard⟩ := ih (by omega) hghot
    -- inside the cold cluster there are no new edges
    have hgN' : endOf ends g ∈ cluster ends (grown ends O σ ε (start j)) v := by
      rw [hN, mem_cluster] at hgN
      obtain ⟨w⟩ := hgN
      rw [mem_cluster]
      have key : ∀ {x y : V} (w : (LabelledCycles.graph ends
          (grown ends O σ ε (start j + i))).Walk x y), x ∈ N →
          (LabelledCycles.graph ends (grown ends O σ ε (start j))).Reachable x y := by
        intro x y w hx
        induction w with
        | nil => rfl
        | @cons x u y hadj w ih' =>
          obtain ⟨g', hg', h1', h2'⟩ := exists_half_of_adj hadj.symm
          have h5 := mem_of_cold (by omega) hhot hg' (h1'.symm ▸ hx)
          have h6 := endOf_reachable (ends := ends) h5
          rw [h1', h2'] at h6
          refine h6.trans (ih' ?_)
          rw [hN, mem_cluster] at hx ⊢
          exact hx.trans (h6.mono (graph_mono (grown_mono (Nat.le_add_right _ _))))
      exact key w (self_mem_cluster _ v)
    obtain ⟨q₁, hq₁, hrel₁⟩ := hpath _ v _ hgN'
    have hsingle : relBd ends O (Pi.single g.1 1) =
        EndpointPairing.mark (endOf ends g) (endOf ends (mirror g)) := by
      funext w
      rw [relBd_eq_ite, ite_eq_right (hO w), bd_single]
      obtain ⟨e, b⟩ := g
      cases b
      · rfl
      · exact congrFun (EndpointPairing.mark_comm _ _) w
    refine ⟨a, hact, q₁ + Pi.single g.1 1 + p, ?_, ?_, ?_⟩
    · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ (single_mem_supp heF 1))
        (supp_mono hsub hp)
      exact supp_mono (inter_subset_inter_left (grown_mono (Nat.le_add_right _ _))) hq₁
    · rw [map_add, map_add, hrel₁, hsingle, hprel, mark_add_mark, mark_add_mark]
    · have h5 : univ.filter ((q₁ + Pi.single g.1 1 + p : E → F2) · ≠ 0) \
          grown ends O σ ε (start j) ⊆
          insert g.1 (univ.filter (p · ≠ 0) \ grown ends O σ ε (start j)) := by
        intro e' he'
        obtain ⟨h6, h7⟩ := mem_sdiff.1 he'
        by_contra hno
        simp only [mem_insert, mem_sdiff, mem_filter, mem_univ, true_and, not_or, not_and,
          not_not] at hno
        have h8 : q₁ e' = 0 := hq₁ e' fun h => h7 (mem_inter.1 h).2
        have h9 : p e' = 0 := by by_contra h; exact h7 (hno.2 h)
        exact (mem_filter.1 h6).2 (by simp [h8, h9, hno.1])
      refine (card_le_card h5).trans ((card_insert_le _ _).trans ?_)
      omega

/-- **Hot vertices have short paths to active clusters**: at most `|V|` edges, at most `i` of them
new; and at most `R` edges, unless there is a dense connected set of more than `R` edges. -/
theorem exists_reach (hO : ∀ v, ¬ O v) {z : E → F2} {ε : Finset E} {j i : ℕ} (hi : i ≤ 2 ^ j)
    {v : V} (hv : Hot ends O (relBd ends O z) (grown ends O (relBd ends O z) ε (start j))
      (grown ends O (relBd ends O z) ε (start j + i)) v) :
    ∃ a k, IsActive O (relBd ends O z)
        (cluster ends (grown ends O (relBd ends O z) ε (start j)) a) ∧
      Reach ends (grown ends O (relBd ends O z) ε (start j)) k (min i (Fintype.card V - 1)) v a ∧
      k ≤ Fintype.card V ∧
      ∀ R, 1 ≤ R → R < k → ∃ T : Finset E, R + 1 ≤ #T ∧
        (edgeGraph ends O).IsConnectedFinset T ∧ #T ≤ 58 * #(T ∩ faults z ε) := by
  classical
  obtain ⟨F, hF, hFU, hs, -, C, hC, hCz⟩ := exists_forest (ends := ends) hO z ε
  obtain ⟨a, hact, p, hp, hrel, hcard⟩ := exists_forest_path hO hs hi hv
  by_cases hva : v = a
  · subst hva
    exact ⟨v, 0, hact, .nil, Nat.zero_le _, fun R _ h => absurd h (Nat.not_lt_zero R)⟩
  have h1 := reach_of_reachable (X := grown ends O (relBd ends O z) ε (start j))
    (reachable_of_mark hO hrel)
  refine ⟨a, _, hact, h1.mono le_rfl (by omega), min_le_right _ _, fun R hR1 hR => ?_⟩
  obtain ⟨T, h2, h3, h4⟩ := exists_witness_of_path hO hF hFU hs hC hCz
    (supp_mono inter_subset_left hp) hva hrel
  have h5 := card_le_card h3
  exact ⟨T, by omega, h2, by omega⟩

/-- **The depth of the clusters.** If a vertex has depth more than `R ≥ 1` in its cluster at the
beginning of a stage, there is a dense connected set of more than `R` edges. -/
theorem exists_witness_of_dep (hO : ∀ v, ¬ O v) {z : E → F2} {ε : Finset E} {num : V → ℕ}
    {t R : ℕ} (hR1 : 1 ≤ R) {v : V}
    (hv : R < dep ends O num (grown ends O (relBd ends O z) ε t) v) :
    ∃ T : Finset E, R + 1 ≤ #T ∧ (edgeGraph ends O).IsConnectedFinset T ∧
      #T ≤ 58 * #(T ∩ faults z ε) := by
  classical
  obtain ⟨F, hF, hFU, hs, -, C, hC, hCz⟩ := exists_forest (ends := ends) hO z ε
  set X := grown ends O (relBd ends O z) ε t
  obtain ⟨u, hu, hdep, -⟩ := exists_dep_eq (ends := ends) (O := O) (num := num) (X := X) v
  have hvu : v ≠ u := by rintro rfl; rw [hdep, SimpleGraph.dist_self] at hv; omega
  obtain ⟨p, hp, hrel⟩ := exists_path hs (fun w _ => hO w) (self_mem_cluster X v)
    (mem_cluster.2 hu.symm)
  obtain ⟨T, h2, h3, h4⟩ := exists_witness_of_path hO hF hFU hs hC hCz
    (supp_mono inter_subset_left hp) hvu hrel
  -- the path is at least as long as the distance
  have hreach := reachable_of_mark hO hrel
  have hsub : univ.filter (p · ≠ 0) ⊆ X := fun e he => by
    by_contra h
    exact (mem_filter.1 he).2 (hp e fun h' => h (mem_inter.1 h').2)
  have hdist : (LabelledCycles.graph ends X).dist v u ≤ #(univ.filter (p · ≠ 0)) := by
    have key : ∀ {k c : ℕ} {x u : V}, Reach ends X k c x u → c = 0 →
        (LabelledCycles.graph ends X).Reachable x u ∧
          (LabelledCycles.graph ends X).dist x u ≤ k := by
      intro k c x u h hc
      induction h with
      | nil => exact ⟨.refl _, by simp⟩
      | @step k c g a _ ih =>
        have hg : g.1 ∈ X := by by_contra h; simp [h] at hc
        obtain ⟨h5, h6⟩ := ih (by omega)
        have h7 := endOf_reachable (ends := ends) hg
        refine ⟨h7.trans h5, ?_⟩
        by_cases heq : endOf ends g = endOf ends (mirror g)
        · rw [heq]; omega
        obtain ⟨w, hw⟩ := h5.exists_walk_length_eq_dist
        have hadj : (LabelledCycles.graph ends X).Adj (endOf ends g) (endOf ends (mirror g)) := by
          refine ⟨heq, g.1, hg, ?_⟩
          obtain ⟨e, b⟩ := g
          cases b
          · rfl
          · exact Sym2.eq_swap
        refine (SimpleGraph.dist_le (.cons hadj w)).trans ?_
        rw [SimpleGraph.Walk.length_cons, hw]
        omega
    have h5 := reach_of_reachable (X := X) hreach
    rw [sdiff_eq_empty_iff_subset.2 hsub, card_empty, Nat.zero_min] at h5
    exact (key h5 rfl).2.trans (min_le_left _ _)
  rw [SimpleGraph.dist_comm] at hdist
  have h5 := card_le_card h3
  exact ⟨T, by omega, h2, by omega⟩

end UnionFind.Doubling
