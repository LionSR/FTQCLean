/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.Rounds

/-!
# Clusters of the union-find decoder, round by round

The half-edges after `t` rounds of growth (`UnionFind.halves`), the edges grown completely after
`t` rounds (`UnionFind.grownAt`), and the clusters after `t` rounds as sets of vertices
(`UnionFind.cluster`). A cluster is *active* (`UnionFind.IsActive`) if it contains no open vertex
and an odd number of vertices of the syndrome; these are the clusters that grow in the next round.

For an edge `e`, `UnionFind.activity t e` is the number of active clusters with exactly one end
of `e` inside. An edge collects at most one unit of activity for each of its halves that is grown,
hence at most `2` (`sum_activity_le`), and a completed edge that joins different clusters until it
is completed collects exactly `2` (`two_le_sum_activity`). These are the two sides of the
accounting of a uniform moat growth (Goemans–Williamson). In discrete rounds the upper bound needs
an argument, because two active clusters could grow towards each other over a single remaining
half-edge. This never happens: the number of rounds in which the cluster of `v` was active has
the parity of the time, for every vertex `v` of an active cluster (`growth_parity`).

## Main results

* `exists_growthForest`: a relative forest that spans the grown edges after *every* round.
* `growth_parity`: the parity invariant of the growth.
* `two_le_sum_activity`, `sum_activity_le`: the accounting per edge.
-/

open Finset Peeling

namespace UnionFind

variable {V E : Type*} [Fintype V]

/-! ### Clusters of a set of edges -/

section Cluster

variable (ends : E → V × V)

open Classical in
/-- The vertices joined to `v` by edges of `X`. -/
noncomputable def cluster (X : Finset E) (v : V) : Finset V :=
  univ.filter ((LabelledCycles.graph ends X).Reachable v)

/-- Exactly one end of `e` lies in `N`. -/
def Crosses (N : Finset V) (e : E) : Prop := ¬ ((ends e).1 ∈ N ↔ (ends e).2 ∈ N)

instance [DecidableEq V] (N : Finset V) : DecidablePred (Crosses ends N) := fun _ => by
  unfold Crosses; infer_instance

variable {ends}

theorem mem_cluster {X : Finset E} {v w : V} :
    w ∈ cluster ends X v ↔ (LabelledCycles.graph ends X).Reachable v w := by
  simp [cluster]

theorem self_mem_cluster (X : Finset E) (v : V) : v ∈ cluster ends X v :=
  mem_cluster.2 (SimpleGraph.Reachable.refl _)

theorem cluster_eq_of_mem {X : Finset E} {v w : V} (h : w ∈ cluster ends X v) :
    cluster ends X w = cluster ends X v := by
  ext x
  rw [mem_cluster] at h
  simp only [mem_cluster]
  exact ⟨fun hx => h.trans hx, fun hx => h.symm.trans hx⟩

theorem cluster_eq_iff {X : Finset E} {v w : V} :
    cluster ends X w = cluster ends X v ↔ w ∈ cluster ends X v :=
  ⟨fun h => h ▸ self_mem_cluster X w, cluster_eq_of_mem⟩

omit [Fintype V] in
theorem graph_mono {X Y : Finset E} (h : X ⊆ Y) :
    LabelledCycles.graph ends X ≤ LabelledCycles.graph ends Y :=
  fun _ _ ⟨hne, i, hi, hfp⟩ => ⟨hne, i, h hi, hfp⟩

theorem cluster_mono {X Y : Finset E} (h : X ⊆ Y) (v : V) :
    cluster ends X v ⊆ cluster ends Y v := fun _ hw =>
  mem_cluster.2 ((mem_cluster.1 hw).mono (graph_mono h))

omit [Fintype V] in
theorem reachable_ends {X : Finset E} {e : E} (he : e ∈ X) :
    (LabelledCycles.graph ends X).Reachable (ends e).1 (ends e).2 := by
  by_cases hne : (ends e).1 = (ends e).2
  · rw [hne]
  · exact (show (LabelledCycles.graph ends X).Adj (ends e).1 (ends e).2 from
      ⟨hne, e, he, rfl⟩).reachable

/-- An edge of `X` crosses no cluster of `X`. -/
theorem not_crosses_of_mem {X : Finset E} {e : E} (he : e ∈ X) (v : V) :
    ¬ Crosses ends (cluster ends X v) e := by
  simp only [Crosses, not_not, mem_cluster]
  exact ⟨fun h => h.trans (reachable_ends he), fun h => h.trans (reachable_ends he).symm⟩

/-- An edge crossing a cluster joins two different clusters. -/
theorem notMem_cluster_of_crosses {X : Finset E} {e : E} {v : V}
    (h : Crosses ends (cluster ends X v) e) : (ends e).2 ∉ cluster ends X (ends e).1 := by
  intro h'
  refine h ?_
  simp only [mem_cluster] at h' ⊢
  exact ⟨fun h => h.trans h', fun h => h.trans h'.symm⟩

/-- A cluster crossed by `e` is the cluster of an end of `e`. -/
theorem eq_of_crosses {X : Finset E} {e : E} {v : V} (h : Crosses ends (cluster ends X v) e) :
    cluster ends X v = cluster ends X (ends e).1 ∨
      cluster ends X v = cluster ends X (ends e).2 := by
  classical
  by_cases h1 : (ends e).1 ∈ cluster ends X v
  · exact Or.inl (cluster_eq_of_mem h1).symm
  · by_cases h2 : (ends e).2 ∈ cluster ends X v
    · exact Or.inr (cluster_eq_of_mem h2).symm
    · exact absurd (iff_of_false h1 h2) h

/-- A function whose sum over each cluster in a union `N` of clusters is zero has sum zero over
`N`. -/
theorem sum_eq_zero_of_clusters {M : Type*} [AddCommMonoid M] {X : Finset E} {N : Finset V}
    {h : V → M} (hN : ∀ v ∈ N, cluster ends X v ⊆ N)
    (h0 : ∀ v ∈ N, ∑ w ∈ cluster ends X v, h w = 0) : ∑ w ∈ N, h w = 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := cluster ends X) (t := N.image (cluster ends X))
    (fun i hi => mem_image_of_mem _ hi)]
  refine Finset.sum_eq_zero fun S hS => ?_
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hS
  have : N.filter (fun w => cluster ends X w = cluster ends X v) = cluster ends X v := by
    ext w
    rw [mem_filter, cluster_eq_iff]
    exact ⟨fun h => h.2, fun h => ⟨hN v hv h, h⟩⟩
  rw [this]
  exact h0 v hv

open Classical in
/-- The clusters of `X`. -/
noncomputable def clusters (ends : E → V × V) (X : Finset E) : Finset (Finset V) :=
  univ.image (cluster ends X)

theorem mem_clusters {X : Finset E} {S : Finset V} :
    S ∈ clusters ends X ↔ ∃ v, cluster ends X v = S := by simp [clusters]

theorem cluster_mem_clusters (X : Finset E) (v : V) : cluster ends X v ∈ clusters ends X :=
  mem_clusters.2 ⟨v, rfl⟩

end Cluster

/-! ### Rounds of growth -/

section Rounds

variable [Fintype E] [DecidableEq E]
variable (ends : E → V × V) (O : V → Prop) (σ : V → F2) (ε : Finset E)

/-- The half-edges after `t` rounds of growth from the erasure `ε` and the syndrome `σ`. -/
noncomputable def halves (t : ℕ) : Finset (E × Bool) := (grow ends O σ)^[t] (initHalves ε)

/-- The edges grown completely after `t` rounds. -/
noncomputable def grownAt (t : ℕ) : Finset E := grownEdges (halves ends O σ ε t)

/-- A set of vertices is **active** if it contains no open vertex and an odd number of vertices
of the syndrome. Active clusters are those that grow. -/
def IsActive (N : Finset V) : Prop := (∀ v ∈ N, ¬ O v) ∧ ∑ v ∈ N, σ v = 1

variable {ends O σ ε}

theorem halves_zero : halves ends O σ ε 0 = initHalves ε := rfl

theorem halves_succ (t : ℕ) :
    halves ends O σ ε (t + 1) = grow ends O σ (halves ends O σ ε t) := by
  unfold halves; rw [Function.iterate_succ_apply']

theorem halves_mono : Monotone (halves ends O σ ε) :=
  monotone_nat_of_le_succ fun t => by rw [halves_succ]; exact subset_grow σ _

theorem mem_grownAt {t : ℕ} {e : E} :
    e ∈ grownAt ends O σ ε t ↔
      (e, false) ∈ halves ends O σ ε t ∧ (e, true) ∈ halves ends O σ ε t := by
  simp [grownAt, grownEdges]

theorem grownAt_mono : Monotone (grownAt ends O σ ε) := fun _ _ h e he => by
  rw [mem_grownAt] at he ⊢
  exact ⟨halves_mono h he.1, halves_mono h he.2⟩

theorem grownAt_zero : grownAt ends O σ ε 0 = ε := by
  ext e; simp [mem_grownAt, halves_zero, initHalves]

theorem grownAt_card : grownAt ends O σ ε (Fintype.card (E × Bool)) = ufErasure ends O σ ε := rfl

theorem halves_eq_of_card_le {t : ℕ} (ht : Fintype.card (E × Bool) ≤ t) :
    halves ends O σ ε t = finalHalves ends O σ ε := by
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t _ ih => rw [halves_succ, ih, grow_finalHalves]

theorem grownAt_subset_ufErasure (t : ℕ) : grownAt ends O σ ε t ⊆ ufErasure ends O σ ε := by
  have h := grownAt_mono (ends := ends) (O := O) (σ := σ) (ε := ε)
    (le_max_left t (Fintype.card (E × Bool)))
  rwa [grownAt, grownAt, halves_eq_of_card_le (le_max_right t _)] at h

theorem isOdd_inl_iff {H : Finset (E × Bool)} {v : V} :
    IsOdd ends O H σ (.inl v) ↔ IsActive O σ (cluster ends (grownEdges H) v) := by
  classical
  have hfilter : univ.filter (fun w => (halfGraph ends H).Reachable (.inl v) (.inl w)) =
      cluster ends (grownEdges H) v := by
    ext w; rw [mem_cluster, mem_filter, reachable_iff]; simp
  unfold IsOdd IsActive
  rw [hfilter]
  simp only [reachable_iff, mem_cluster]

omit [Fintype E] [DecidableEq E] in
theorem isOdd_congr {H : Finset (E × Bool)} {p q : V ⊕ E} (h : (halfGraph ends H).Reachable p q)
    (hp : IsOdd ends O H σ p) : IsOdd ends O H σ q := by
  classical
  have hiff : ∀ v, (halfGraph ends H).Reachable q (.inl v) ↔
      (halfGraph ends H).Reachable p (.inl v) := fun v =>
    ⟨fun hv => h.trans hv, fun hv => h.symm.trans hv⟩
  refine ⟨fun v hv => hp.1 v ((hiff v).1 hv), ?_⟩
  simp only [hiff]
  exact hp.2

/-- **Which half-edges are grown in a round**: the half `h` is grown if the cluster of its vertex
is active, or if a half of the same edge is already grown from an active cluster. -/
theorem mem_grow_iff {H : Finset (E × Bool)} {h : E × Bool} :
    h ∈ grow ends O σ H ↔ h ∈ H ∨ IsActive O σ (cluster ends (grownEdges H) (endOf ends h)) ∨
      ∃ b, (h.1, b) ∈ H ∧ IsActive O σ (cluster ends (grownEdges H) (endOf ends (h.1, b))) := by
  classical
  simp only [grow, mem_union, mem_filter, mem_univ, true_and, ← isOdd_inl_iff]
  constructor
  · rintro (h1 | ⟨p, hp, hr | hr⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl (isOdd_congr hr hp))
    · right; right
      have hodd := isOdd_congr hr hp
      obtain ⟨v, hv⟩ : ∃ v, (halfGraph ends H).Reachable (.inr h.1) (.inl v) := by
        by_contra hne
        push Not at hne
        have := hodd.2
        rw [Finset.filter_false_of_mem (fun v _ => hne v), Finset.sum_empty] at this
        exact zero_ne_one this
      obtain ⟨w⟩ := hv
      cases w with
      | cons hadj w =>
        obtain ⟨k, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hadj
        · cases h1
        · have hk1 : k.1 = h.1 := (Sum.inr.inj h2).symm
          have hk' : (h.1, k.2) = k := by rw [← hk1]
          refine ⟨k.2, by rw [hk']; exact hk, ?_⟩
          rw [hk']
          refine isOdd_congr (SimpleGraph.Adj.reachable ?_) hodd
          have := (adj_of_mem (ends := ends) hk).symm
          rwa [hk1] at this
  · rintro (h1 | h1 | ⟨b, hb, h1⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨_, h1, Or.inl (SimpleGraph.Reachable.refl _)⟩
    · exact Or.inr ⟨_, h1, Or.inr (adj_of_mem hb).reachable⟩

end Rounds

/-! ### The growth forest -/

section Forest

variable [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

omit [Fintype V] [DecidableEq E] in
/-- A relative forest inside `X` extends to a relative forest spanning `X`. -/
theorem exists_spans_extending {X F₀ : Finset E} (hF₀ : IsForest ends O F₀) (h : F₀ ⊆ X) :
    ∃ F, F₀ ⊆ F ∧ IsForest ends O F ∧ Spans ends O X F := by
  classical
  have hne : (X.powerset.filter fun F => F₀ ⊆ F ∧ IsForest ends O F).Nonempty :=
    ⟨F₀, mem_filter.2 ⟨mem_powerset.2 h, Subset.rfl, hF₀⟩⟩
  obtain ⟨F, hFmem, hFmax⟩ := exists_max_image _ Finset.card hne
  obtain ⟨hFX, hF0, hF⟩ := mem_filter.1 hFmem
  rw [mem_powerset] at hFX
  refine ⟨F, hF0, hF, spans_of_maximal hF hFX fun x hx hxF h => ?_⟩
  have := hFmax (insert x F) (mem_filter.2
    ⟨mem_powerset.2 (insert_subset hx hFX), hF0.trans (subset_insert _ _), h⟩)
  rw [card_insert_of_notMem hxF] at this
  omega

omit [Fintype V] in
/-- Along an increasing sequence of edge sets some relative forest spans every term. -/
theorem exists_forest_spans_all {K : ℕ → Finset E} (hK : Monotone K) (T : ℕ) :
    ∃ F, F ⊆ K T ∧ IsForest ends O F ∧ ∀ t ≤ T, Spans ends O (K t) (F ∩ K t) := by
  induction T with
  | zero =>
    obtain ⟨F, hF, hs⟩ := exists_spans (ends := ends) (O := O) (K 0)
    refine ⟨F, hs.1, hF, fun t ht => ?_⟩
    obtain rfl : t = 0 := by omega
    rwa [inter_eq_left.2 hs.1]
  | succ T ih =>
    obtain ⟨F, hFK, hF, hs⟩ := ih
    obtain ⟨F', hFF', hF', hs'⟩ := exists_spans_extending hF (hFK.trans (hK (Nat.le_succ T)))
    refine ⟨F', hs'.1, hF', fun t ht => ?_⟩
    rcases Nat.lt_or_ge T t with h | h
    · obtain rfl : t = T + 1 := by omega
      rwa [inter_eq_left.2 hs'.1]
    · refine ⟨inter_subset_right, fun z hz => ?_⟩
      obtain ⟨a, ha, hrel⟩ := (hs t h).2 z hz
      exact ⟨a, supp_mono (inter_subset_inter_right hFF') ha, hrel⟩

/-- **The growth forest**: a spanning relative forest `F` of the grown erasure which spans the
grown edges after every round. (The forest of the edges that joined two clusters when they were
completed.) -/
theorem exists_growthForest (σ : V → F2) (ε : Finset E) :
    ∃ F, IsForest ends O F ∧ F ⊆ ufErasure ends O σ ε ∧
      ∀ t, Spans ends O (grownAt ends O σ ε t) (F ∩ grownAt ends O σ ε t) := by
  obtain ⟨F, hFK, hF, hs⟩ := exists_forest_spans_all (ends := ends) (O := O)
    (grownAt_mono (ends := ends) (O := O) (σ := σ) (ε := ε)) (Fintype.card (E × Bool))
  refine ⟨F, hF, hFK, fun t => ?_⟩
  rcases le_total t (Fintype.card (E × Bool)) with h | h
  · exact hs t h
  · have h1 := hs _ le_rfl
    have h2 : grownAt ends O σ ε t = grownAt ends O σ ε (Fintype.card (E × Bool)) := by
      unfold grownAt; rw [halves_eq_of_card_le h, halves_eq_of_card_le le_rfl]
    rwa [h2]

/-- An edge of a forest spanning `X` that is not in `X` joins two different clusters of `X`. -/
theorem notMem_cluster_of_forest {F X : Finset E} (hF : IsForest ends O F)
    (hs : Spans ends O X (F ∩ X)) {e : E} (heF : e ∈ F) (heX : e ∉ X) :
    (ends e).2 ∉ cluster ends X (ends e).1 := by
  intro h
  obtain ⟨z, hz, hbd⟩ := bd_of_reachable (mem_cluster.1 h)
  obtain ⟨a, ha, hrel⟩ := hs.2 z hz
  have h1 : relBd ends O a = relBd ends O (Pi.single e 1) := by
    rw [hrel]; funext v; rw [relBd_eq_ite z, relBd_eq_ite (Pi.single e 1), hbd, bd_single]
  have h2 := hF.eq_of_relBd_eq (supp_mono inter_subset_left ha) (single_mem_supp heF 1) h1
  have h3 := ha e (fun h => heX (mem_inter.1 h).2)
  rw [h2, Pi.single_eq_same] at h3
  exact one_ne_zero h3

end Forest

/-! ### The accounting per edge -/

section Activity

variable [Fintype E] [DecidableEq E] (ends : E → V × V) (O : V → Prop) (σ : V → F2) (ε : Finset E)

open Classical in
/-- The number of active clusters after `t` rounds with exactly one end of `e` inside. -/
noncomputable def activity (t : ℕ) (e : E) : ℕ :=
  #((clusters ends (grownAt ends O σ ε t)).filter fun S => IsActive O σ S ∧ Crosses ends S e)

variable {ends O σ ε}

theorem activity_eq_zero_of_mem {t : ℕ} {e : E} (he : e ∈ grownAt ends O σ ε t) :
    activity ends O σ ε t e = 0 := by
  classical
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun S hS h => ?_)
  obtain ⟨v, rfl⟩ := mem_clusters.1 hS
  exact not_crosses_of_mem he v h.2

open Classical in
/-- The activity of an edge between two different clusters: one unit for each active one. -/
theorem activity_eq {t : ℕ} {e : E}
    (he : (ends e).2 ∉ cluster ends (grownAt ends O σ ε t) (ends e).1) :
    activity ends O σ ε t e =
      (if IsActive O σ (cluster ends (grownAt ends O σ ε t) (ends e).1) then 1 else 0) +
      (if IsActive O σ (cluster ends (grownAt ends O σ ε t) (ends e).2) then 1 else 0) := by
  set X := grownAt ends O σ ε t
  have hne : cluster ends X (ends e).1 ≠ cluster ends X (ends e).2 := fun h =>
    he (h ▸ self_mem_cluster X _)
  have he' : (ends e).1 ∉ cluster ends X (ends e).2 := fun h => hne (cluster_eq_of_mem h)
  have hset : (clusters ends X).filter (fun S => IsActive O σ S ∧ Crosses ends S e) =
      ({cluster ends X (ends e).1, cluster ends X (ends e).2} : Finset (Finset V)).filter
        (IsActive O σ) := by
    ext S
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hS, h1, h2⟩
      obtain ⟨v, rfl⟩ := mem_clusters.1 hS
      exact ⟨eq_of_crosses h2, h1⟩
    · rintro ⟨rfl | rfl, h1⟩
      · exact ⟨cluster_mem_clusters _ _, h1, fun h => he (h.1 (self_mem_cluster _ _))⟩
      · exact ⟨cluster_mem_clusters _ _, h1, fun h => he' (h.2 (self_mem_cluster _ _))⟩
  unfold activity
  rw [hset, filter_insert, filter_singleton]
  split_ifs with h1 h2 h2
  · rw [card_pair hne]
  · simp
  · simp
  · simp

theorem mem_grownAt_iff_forall {t : ℕ} {e : E} :
    e ∈ grownAt ends O σ ε t ↔ ∀ b, (e, b) ∈ halves ends O σ ε t := by
  rw [mem_grownAt, Bool.forall_bool]

/-- Half-edge membership in one round, in terms of the two clusters of the edge. -/
theorem mem_halves_succ {t : ℕ} {e : E} {b : Bool} :
    (e, b) ∈ halves ends O σ ε (t + 1) ↔ (e, b) ∈ halves ends O σ ε t ∨
      IsActive O σ (cluster ends (grownAt ends O σ ε t) (endOf ends (e, b))) ∨
      ((e, !b) ∈ halves ends O σ ε t ∧
        IsActive O σ (cluster ends (grownAt ends O σ ε t) (endOf ends (e, !b)))) := by
  rw [halves_succ, mem_grow_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro (h | ⟨c, hc, h⟩)
    · exact Or.inl h
    · by_cases hcb : c = b
      · subst hcb; exact Or.inl h
      · obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
        exact Or.inr ⟨hc, h⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, h1, h2⟩

open Classical in
/-- The number of halves of `e` grown after `t` rounds. -/
noncomputable def halfCount (ends : E → V × V) (O : V → Prop) (σ : V → F2) (ε : Finset E)
    (t : ℕ) (e : E) : ℕ :=
  (if (e, false) ∈ halves ends O σ ε t then 1 else 0) +
    (if (e, true) ∈ halves ends O σ ε t then 1 else 0)

theorem halfCount_le_two (t : ℕ) (e : E) : halfCount ends O σ ε t e ≤ 2 := by
  unfold halfCount; split_ifs <;> omega

theorem halfCount_eq_two_iff {t : ℕ} {e : E} :
    halfCount ends O σ ε t e = 2 ↔ e ∈ grownAt ends O σ ε t := by
  rw [mem_grownAt]; unfold halfCount
  split_ifs <;> simp_all

theorem halfCount_zero_of_notMem {e : E} (he : e ∉ ε) : halfCount ends O σ ε 0 e = 0 := by
  simp [halfCount, halves_zero, initHalves, he]

open Classical in
/-- The **age** of a vertex after `t` rounds: the number of rounds in which its cluster was
active. -/
noncomputable def age (ends : E → V × V) (O : V → Prop) (σ : V → F2) (ε : Finset E)
    (t : ℕ) (v : V) : ℕ :=
  #((range t).filter fun s => IsActive O σ (cluster ends (grownAt ends O σ ε s) v))

open Classical in
theorem age_succ (t : ℕ) (v : V) : age ends O σ ε (t + 1) v = age ends O σ ε t v +
    if IsActive O σ (cluster ends (grownAt ends O σ ε t) v) then 1 else 0 := by
  unfold age
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

open Classical in
/-- One round on an edge between different clusters, not both active with one half grown: each
active cluster grows one half. -/
private theorem halfCount_succ_of_even {t : ℕ} {e : E} (hmem : e ∉ grownAt ends O σ ε t)
    (hpar : IsActive O σ (cluster ends (grownAt ends O σ ε t) (ends e).1) →
      IsActive O σ (cluster ends (grownAt ends O σ ε t) (ends e).2) →
      halfCount ends O σ ε t e ≠ 1) :
    halfCount ends O σ ε (t + 1) e = halfCount ends O σ ε t e +
      ((if IsActive O σ (cluster ends (grownAt ends O σ ε t) (ends e).1) then 1 else 0) +
      (if IsActive O σ (cluster ends (grownAt ends O σ ε t) (ends e).2) then 1 else 0)) := by
  have h1 := mem_halves_succ (ends := ends) (O := O) (σ := σ) (ε := ε) (t := t) (e := e)
    (b := false)
  have h2 := mem_halves_succ (ends := ends) (O := O) (σ := σ) (ε := ε) (t := t) (e := e)
    (b := true)
  simp only [endOf_false, endOf_true, Bool.not_false, Bool.not_true] at h1 h2
  rw [mem_grownAt] at hmem
  unfold halfCount at hpar ⊢
  simp only [h1, h2]
  by_cases a1 : (e, false) ∈ halves ends O σ ε t <;>
  by_cases a2 : (e, true) ∈ halves ends O σ ε t <;>
  by_cases a3 : IsActive O σ (cluster ends (grownAt ends O σ ε t) (ends e).1) <;>
  by_cases a4 : IsActive O σ (cluster ends (grownAt ends O σ ε t) (ends e).2) <;>
  simp [a1, a2, a3, a4] at hmem hpar ⊢

theorem notMem_cluster_of_le {s t : ℕ} (h : s ≤ t) {u v : V}
    (hv : v ∉ cluster ends (grownAt ends O σ ε t) u) :
    v ∉ cluster ends (grownAt ends O σ ε s) u := fun h' =>
  hv (cluster_mono (grownAt_mono h) u h')

theorem notMem_grownAt_of_notMem_cluster {t : ℕ} {e : E}
    (h : (ends e).2 ∉ cluster ends (grownAt ends O σ ε t) (ends e).1) :
    e ∉ grownAt ends O σ ε t := fun h' => h (mem_cluster.2 (reachable_ends h'))

/-- **Parity of the growth.** After `t` rounds: (i) the vertices of one cluster have ages of the
same parity; (ii) in an active cluster this is the parity of `t`; (iii) on an edge between
different clusters the number of grown halves is the sum of the ages of its ends. So two active
clusters never grow towards each other over a single remaining half-edge. -/
theorem growth_parity (t : ℕ) :
    (∀ u, ∀ v ∈ cluster ends (grownAt ends O σ ε t) u,
      Even (age ends O σ ε t u + age ends O σ ε t v)) ∧
    (∀ v, IsActive O σ (cluster ends (grownAt ends O σ ε t) v) →
      Even (age ends O σ ε t v + t)) ∧
    (∀ e, (ends e).2 ∉ cluster ends (grownAt ends O σ ε t) (ends e).1 →
      halfCount ends O σ ε t e = age ends O σ ε t (ends e).1 + age ends O σ ε t (ends e).2) := by
  classical
  induction t with
  | zero =>
    have h0 : ∀ v, age ends O σ ε 0 v = 0 := fun v => by simp [age]
    refine ⟨fun u v _ => by simp [h0], fun v _ => by simp [h0], fun e he => ?_⟩
    rw [h0, h0, halfCount_zero_of_notMem]
    have := notMem_grownAt_of_notMem_cluster he
    rwa [grownAt_zero] at this
  | succ t ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    -- the sum of the ages counts the grown halves, also when the round completes the edge
    have h3 : ∀ e, (ends e).2 ∉ cluster ends (grownAt ends O σ ε t) (ends e).1 →
        halfCount ends O σ ε (t + 1) e =
          age ends O σ ε (t + 1) (ends e).1 + age ends O σ ε (t + 1) (ends e).2 := by
      intro e he
      rw [halfCount_succ_of_even (notMem_grownAt_of_notMem_cluster he), ih3 e he, age_succ,
        age_succ]
      · omega
      · intro h1 h2 h
        have h4 := ih2 _ h1
        have h5 := ih2 _ h2
        have h6 := ih3 e he
        rw [Nat.even_iff] at h4 h5
        omega
    have h1 : ∀ u, ∀ v ∈ cluster ends (grownAt ends O σ ε (t + 1)) u,
        Even (age ends O σ ε (t + 1) u + age ends O σ ε (t + 1) v) := by
      intro u v hv
      obtain ⟨w⟩ := mem_cluster.1 hv
      clear hv
      induction w with
      | nil => exact ⟨_, rfl⟩
      | @cons a b c hadj w ih =>
        have hab : Even (age ends O σ ε (t + 1) a + age ends O σ ε (t + 1) b) := by
          obtain ⟨-, e, he, hfp⟩ := hadj
          have key : Even (age ends O σ ε (t + 1) (ends e).1 +
              age ends O σ ε (t + 1) (ends e).2) := by
            by_cases hcl : (ends e).2 ∈ cluster ends (grownAt ends O σ ε t) (ends e).1
            · have h4 := ih1 _ _ hcl
              rw [age_succ, age_succ, cluster_eq_of_mem hcl]
              rw [Nat.even_iff] at h4 ⊢
              split_ifs <;> omega
            · rw [← h3 e hcl, halfCount_eq_two_iff.2 he]
              exact even_two
          unfold LabelledCycles.footprint at hfp
          rcases Sym2.eq_iff.1 hfp with ⟨h4, h5⟩ | ⟨h4, h5⟩
          · rwa [h4, h5] at key
          · rwa [h4, h5, add_comm] at key
        rw [Nat.even_iff] at hab ih ⊢
        omega
    refine ⟨h1, fun v hv => ?_, fun e he => h3 e (notMem_cluster_of_le (Nat.le_succ t) he)⟩
    -- an active cluster contains a cluster that was active in the round before
    have hsub : ∀ u ∈ cluster ends (grownAt ends O σ ε (t + 1)) v,
        cluster ends (grownAt ends O σ ε t) u ⊆ cluster ends (grownAt ends O σ ε (t + 1)) v :=
      fun u hu => cluster_eq_of_mem hu ▸ cluster_mono (grownAt_mono (Nat.le_succ t)) u
    obtain ⟨u, hu, hne⟩ : ∃ u ∈ cluster ends (grownAt ends O σ ε (t + 1)) v,
        ∑ w ∈ cluster ends (grownAt ends O σ ε t) u, σ w ≠ 0 := by
      by_contra h
      push Not at h
      have h4 := hv.2
      rw [sum_eq_zero_of_clusters hsub h] at h4
      exact zero_ne_one h4
    have hact : IsActive O σ (cluster ends (grownAt ends O σ ε t) u) :=
      ⟨fun w hw => hv.1 w (hsub u hu hw), F2.eq_one_of_ne_zero hne⟩
    have h4 := ih2 u hact
    have h5 := h1 v u hu
    have h6 := age_succ (ends := ends) (O := O) (σ := σ) (ε := ε) t u
    simp only [hact, ite_true] at h6
    rw [Nat.even_iff] at h4 h5 ⊢
    omega

/-- **The activity of an edge between different clusters is the number of halves grown in the
round.** -/
theorem halfCount_succ {t : ℕ} {e : E}
    (he : (ends e).2 ∉ cluster ends (grownAt ends O σ ε t) (ends e).1) :
    halfCount ends O σ ε (t + 1) e = halfCount ends O σ ε t e + activity ends O σ ε t e := by
  classical
  obtain ⟨-, h2, h3⟩ := growth_parity (ends := ends) (O := O) (σ := σ) (ε := ε) t
  rw [halfCount_succ_of_even (notMem_grownAt_of_notMem_cluster he), activity_eq he]
  intro h4 h5 h
  have h4 := h2 _ h4
  have h5 := h2 _ h5
  have h6 := h3 e he
  rw [Nat.even_iff] at h4 h5
  omega

theorem halfCount_mono (e : E) : Monotone fun t => halfCount ends O σ ε t e :=
  monotone_nat_of_le_succ fun t => by
    have h1 : (e, false) ∈ halves ends O σ ε t → (e, false) ∈ halves ends O σ ε (t + 1) :=
      fun h => halves_mono (Nat.le_succ t) h
    have h2 : (e, true) ∈ halves ends O σ ε t → (e, true) ∈ halves ends O σ ε (t + 1) :=
      fun h => halves_mono (Nat.le_succ t) h
    unfold halfCount
    split_ifs <;> simp_all

/-- An edge inside a cluster has no activity. -/
theorem activity_eq_zero_of_mem_cluster {t : ℕ} {e : E}
    (he : (ends e).2 ∈ cluster ends (grownAt ends O σ ε t) (ends e).1) :
    activity ends O σ ε t e = 0 := by
  classical
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun S hS h => ?_)
  obtain ⟨v, rfl⟩ := mem_clusters.1 hS
  exact notMem_cluster_of_crosses h.2 he

/-- An edge inside a cluster grows no half unless the cluster is active. -/
theorem halfCount_succ_of_not_isActive {t : ℕ} {e : E}
    (he : (ends e).2 ∈ cluster ends (grownAt ends O σ ε t) (ends e).1)
    (h : ¬ IsActive O σ (cluster ends (grownAt ends O σ ε t) (ends e).1)) :
    halfCount ends O σ ε (t + 1) e = halfCount ends O σ ε t e := by
  classical
  have h1 := mem_halves_succ (ends := ends) (O := O) (σ := σ) (ε := ε) (t := t) (e := e)
    (b := false)
  have h2 := mem_halves_succ (ends := ends) (O := O) (σ := σ) (ε := ε) (t := t) (e := e)
    (b := true)
  simp only [endOf_false, endOf_true, Bool.not_false, Bool.not_true, cluster_eq_of_mem he, h,
    and_false, or_false] at h1 h2
  unfold halfCount
  simp only [h1, h2]

theorem halfCount_add_activity_le (t : ℕ) (e : E) :
    halfCount ends O σ ε t e + activity ends O σ ε t e ≤ halfCount ends O σ ε (t + 1) e := by
  by_cases he : (ends e).2 ∈ cluster ends (grownAt ends O σ ε t) (ends e).1
  · rw [activity_eq_zero_of_mem_cluster he, add_zero]
    exact halfCount_mono e (Nat.le_succ t)
  · exact (halfCount_succ he).ge

/-- **An edge collects at most one unit of activity for each half grown**, hence at most `2`. -/
theorem sum_activity_le (T : ℕ) (e : E) :
    ∑ t ∈ range T, activity ends O σ ε t e ≤ halfCount ends O σ ε T e := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ]
    have := halfCount_add_activity_le (ends := ends) (O := O) (σ := σ) (ε := ε) T e
    omega

/-- An erased edge collects no activity. -/
theorem sum_activity_eq_zero (T : ℕ) {e : E} (he : e ∈ ε) :
    ∑ t ∈ range T, activity ends O σ ε t e = 0 :=
  sum_eq_zero fun t _ => activity_eq_zero_of_mem
    (grownAt_mono (Nat.zero_le t) (by rwa [grownAt_zero]))

/-- **A completed forest edge collects activity `2`**, one unit for each half. -/
theorem two_le_sum_activity [DecidableEq V] [DecidablePred O] {F : Finset E}
    (hF : IsForest ends O F)
    (hs : ∀ t, Spans ends O (grownAt ends O σ ε t) (F ∩ grownAt ends O σ ε t)) {T : ℕ} {e : E}
    (heF : e ∈ F) (heε : e ∉ ε) (heT : e ∈ grownAt ends O σ ε T) :
    2 ≤ ∑ t ∈ range T, activity ends O σ ε t e := by
  have key : ∀ T, halfCount ends O σ ε T e ≤ ∑ t ∈ range T, activity ends O σ ε t e := by
    intro T
    induction T with
    | zero => simp [halfCount_zero_of_notMem heε]
    | succ T ih =>
      rw [sum_range_succ]
      by_cases hmem : e ∈ grownAt ends O σ ε T
      · have h2 := halfCount_eq_two_iff.2 hmem
        have := halfCount_le_two (ends := ends) (O := O) (σ := σ) (ε := ε) (T + 1) e
        omega
      · rw [halfCount_succ (notMem_cluster_of_forest hF (hs T) heF hmem)]
        omega
  exact (halfCount_eq_two_iff.2 heT).ge.trans (key T)

end Activity

end UnionFind
