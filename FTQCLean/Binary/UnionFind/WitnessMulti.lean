/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.Witness

/-!
# Local witnesses for paths through many clusters

`UnionFind.card_linked_le` bounds the linked edges around a vector `p` in the growth forest
by `2 + b` times the number of nearby errors, where `b` is the number of all boundary
vertices of `p`. Here `b` is only the largest number of boundary vertices of `p` in **one** cluster
of the final erasure (`card_linked_le_of_cluster`). So a path that passes through any number
of final clusters, entering and leaving each of them once, still has a constant fraction of faults
in its neighbourhood: `b = 2`.

The proof applies `round_le` to every final cluster separately. In a round without active clusters
inside a final cluster, the edges of the forest inside this cluster do not collect activity, however
many of the boundary vertices lie there.
-/

open Finset Peeling

namespace UnionFind

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]
variable {z : E → F2} {ε F : Finset E} {C p : E → F2} {P : E → Prop} {Z : Finset E}

omit [DecidablePred O] in
theorem mem_activeTouched {σ : V → F2} {Y : Finset E} {t : ℕ} {S : Finset V} :
    S ∈ activeTouched ends O σ ε Y t ↔ S ∈ clusters ends (grownAt ends O σ ε t) ∧
      IsActive O σ S ∧ ∃ e ∈ Y, Crosses ends S e := by simp [activeTouched]

/-- The growth forest realises every boundary realised in the grown erasure, in particular the
syndrome of the error. -/
theorem exists_growthForest_realising (z : E → F2) (ε : Finset E) :
    ∃ F, IsForest ends O F ∧ F ⊆ ufErasure ends O (relBd ends O z) ε ∧
      (∀ t, Spans ends O (grownAt ends O (relBd ends O z) ε t)
        (F ∩ grownAt ends O (relBd ends O z) ε t)) ∧
      (∀ c ∈ supp (ufErasure ends O (relBd ends O z) ε),
        ∃ a ∈ supp F, relBd ends O a = relBd ends O c) ∧
      ∃ C ∈ supp F, relBd ends O C = relBd ends O z := by
  obtain ⟨F, hF, hFU, hs⟩ := exists_growthForest (ends := ends) (O := O) (relBd ends O z) ε
  have hreal : ∀ c ∈ supp (ufErasure ends O (relBd ends O z) ε),
      ∃ a ∈ supp F, relBd ends O a = relBd ends O c := fun c hc => by
    rw [← grownAt_card] at hc
    obtain ⟨a, ha, h⟩ := (hs _).2 c hc
    exact ⟨a, supp_mono inter_subset_left ha, h⟩
  obtain ⟨c, hc, hcz⟩ := realisable_ufErasure (ends := ends) (O := O) (z := z) ε
  obtain ⟨C, hC, hCc⟩ := hreal c hc
  exact ⟨F, hF, hFU, hs, hreal, C, hC, hCc.trans hcz⟩

/-- One round inside the final cluster of `u`. -/
theorem sum_activity_le_of_cluster (hF : IsForest ends O F)
    (hFU : F ⊆ ufErasure ends O (relBd ends O z) ε)
    (hs : ∀ t, Spans ends O (grownAt ends O (relBd ends O z) ε t)
      (F ∩ grownAt ends O (relBd ends O z) ε t))
    (hC : C ∈ supp F) (hCz : relBd ends O C = relBd ends O z) (hp : p ∈ supp F) {B : Finset V}
    (hB : ∀ v, relBd ends O p v ≠ 0 → v ∈ B) (hZ : IsUnionOfComponents ends O P Z)
    (hP : ∀ e, Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e → P e) (t : ℕ)
    {W : Finset E} (hWZ : ∀ e, e ∈ W ↔ e ∈ Z ∧
      Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e) (u : V) :
    ∑ e ∈ W with (ends e).1 ∈ cluster ends (ufErasure ends O (relBd ends O z) ε) u,
        activity ends O (relBd ends O z) ε t e ≤
      (2 + #(B ∩ cluster ends (ufErasure ends O (relBd ends O z) ε) u)) *
        #(activeTouched ends O (relBd ends O z) ε
          (W.filter fun e => (ends e).1 ∈ cluster ends (ufErasure ends O (relBd ends O z) ε) u)
          t) := by
  classical
  set σ := relBd ends O z with hσ
  set X := grownAt ends O σ ε t with hX
  set U := ufErasure ends O σ ε with hU
  set K := cluster ends U u with hK
  set W' := W.filter fun e => (ends e).1 ∈ K with hW'
  set Y := W'.filter fun e => (ends e).2 ∉ cluster ends X (ends e).1 with hYdef
  have hWF : ∀ e ∈ W, e ∈ F := fun e he => ((hWZ e).1 he).2.mem_forest hC hp
  have hfil : ∀ S ∈ clusters ends X, Y.filter (Crosses ends S) = W'.filter (Crosses ends S) := by
    intro S hS
    obtain ⟨v, rfl⟩ := mem_clusters.1 hS
    ext e
    simp only [hYdef, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, notMem_cluster_of_crosses h.2⟩, h.2⟩⟩
  have hset : activeTouched ends O σ ε W' t = (touched ends O X Y).filter (IsActive O σ) := by
    ext S
    simp only [mem_activeTouched, mem_filter, mem_touched, ← mem_clusters]
    constructor
    · rintro ⟨h1, h2, e, he, hcr⟩
      have := (Finset.ext_iff.1 (hfil S h1) e).2 (mem_filter.2 ⟨he, hcr⟩)
      exact ⟨⟨h1, h2.1, e, (mem_filter.1 this).1, hcr⟩, h2⟩
    · rintro ⟨⟨h1, -, e, he, hcr⟩, h2⟩
      exact ⟨h1, h2, e, (mem_filter.1 he).1, hcr⟩
  rw [sum_activity_eq, hset]
  refine le_trans (le_of_eq (sum_congr rfl fun S hS => ?_))
    (round_le hF (hs t) (fun e he => ?_) (fun e he => (mem_filter.1 he).2) (B ∩ K) ?_)
  · obtain ⟨hS, -⟩ := mem_filter.1 hS
    rw [hfil S (mem_clusters.2 (mem_touched.1 hS).1)]
  · exact hWF e (mem_filter.1 (mem_filter.1 he).1).1
  · intro S hS hin hBS
    obtain ⟨⟨v, rfl⟩, hN, f, hf, hfN⟩ := mem_touched.1 hS
    obtain ⟨hfW, hfK⟩ := mem_filter.1 (mem_filter.1 hf).1
    obtain ⟨hfZ, hfl⟩ := (hWZ f).1 hfW
    -- the cluster lies in the final cluster
    have hXU : X ⊆ U := grownAt_subset_ufErasure t
    have hends : ∀ e ∈ W, ((ends e).1 ∈ K ↔ (ends e).2 ∈ K) := fun e he => by
      have := reachable_ends (ends := ends) (hFU (hWF e he))
      rw [hK, mem_cluster, mem_cluster]
      exact ⟨fun h => h.trans this, fun h => h.trans this.symm⟩
    have hinner : ∀ e, Crosses ends (cluster ends X v) e →
        (ends e).1 ∈ cluster ends X v ∨ (ends e).2 ∈ cluster ends X v := fun e he => by
      unfold Crosses at he; tauto
    have hsub : cluster ends X v ⊆ K := by
      have hx : ∀ x ∈ cluster ends X v, x ∈ K → cluster ends X v ⊆ K := fun x hx hxK y hy => by
        have h1 := (mem_cluster.1 hx).symm.trans (mem_cluster.1 hy)
        exact mem_cluster.2 ((mem_cluster.1 hxK).trans (h1.mono (graph_mono hXU)))
      rcases hinner f hfN with h | h
      · exact hx _ h hfK
      · exact hx _ h ((hends f hfW).1 hfK)
    have h1 : ∑ w ∈ cluster ends X v, relBd ends O C w = 0 := by
      rw [hCz]
      by_contra h
      exact hin ⟨hN, F2.eq_one_of_ne_zero h⟩
    have h2 : ∑ w ∈ cluster ends X v, relBd ends O p w = 0 := by
      refine sum_eq_zero fun w hw => ?_
      by_contra h
      exact hBS w (mem_inter.2 ⟨hB w h, hsub hw⟩) hw
    obtain ⟨g, hgf, hgl, hgN⟩ := hfl.exists_ne grownAt_mono hF hN h1 h2 hfN
    have hgZ := mem_component_of_crosses hs hZ hP hN hfl hgl hfN hgN hfZ
    have hgW : g ∈ W := (hWZ g).2 ⟨hgZ, hgl⟩
    have hgK : (ends g).1 ∈ K := (hinner g hgN).elim (fun h => hsub h)
      fun h => (hends g hgW).2 (hsub h)
    refine one_lt_card.2 ⟨f, mem_filter.2 ⟨hf, hfN⟩, g, ?_, hgf.symm⟩
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨hgW, hgK⟩,
      notMem_cluster_of_crosses hgN⟩, hgN⟩

/-- **The local primal–dual bound with boundary vertices counted per cluster.** As
`card_linked_le`, but the boundary set `B` of `p` may be large, if every cluster of the
final erasure contains at most `b` of its vertices. -/
theorem card_linked_le_of_cluster (hF : IsForest ends O F)
    (hFU : F ⊆ ufErasure ends O (relBd ends O z) ε)
    (hs : ∀ t, Spans ends O (grownAt ends O (relBd ends O z) ε t)
      (F ∩ grownAt ends O (relBd ends O z) ε t))
    (hC : C ∈ supp F) (hCz : relBd ends O C = relBd ends O z) (hp : p ∈ supp F) {B : Finset V}
    (hB : ∀ v, relBd ends O p v ≠ 0 → v ∈ B) {b : ℕ}
    (hb : ∀ u, #(B ∩ cluster ends (ufErasure ends O (relBd ends O z) ε) u) ≤ b)
    (hZ : IsUnionOfComponents ends O P Z)
    (hP : ∀ e, Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e → P e)
    (hPz : ∀ e, z e ≠ 0 → P e) :
    #(linkedIn ends O z ε F C p Z \ ε) ≤ (2 + b) * #(Z.filter (z · ≠ 0) \ ε) := by
  classical
  set σ := relBd ends O z with hσ
  set U := ufErasure ends O σ ε with hU
  set W := linkedIn ends O z ε F C p Z with hW
  have hWF : ∀ e ∈ W, e ∈ F := fun e he => (mem_linkedIn.1 he).2.mem_forest hC hp
  -- the activity of one round
  have hround : ∀ t, ∑ e ∈ W, activity ends O σ ε t e ≤
      (2 + b) * #(activeTouched ends O σ ε W t) := by
    intro t
    set 𝒦 := clusters ends U
    have hfib : ∀ e ∈ W, cluster ends U (ends e).1 ∈ 𝒦 := fun e _ => cluster_mem_clusters _ _
    rw [← sum_fiberwise_of_maps_to hfib]
    have hstep : ∀ S ∈ 𝒦, ∑ e ∈ W with cluster ends U (ends e).1 = S, activity ends O σ ε t e ≤
        (2 + b) * #((activeTouched ends O σ ε W t).filter (· ⊆ S)) := by
      intro S hS
      obtain ⟨u, rfl⟩ := mem_clusters.1 hS
      have hfeq : W.filter (fun e => cluster ends U (ends e).1 = cluster ends U u) =
          W.filter fun e => (ends e).1 ∈ cluster ends U u :=
        filter_congr fun e _ => cluster_eq_iff
      rw [hfeq]
      refine (sum_activity_le_of_cluster hF hFU hs hC hCz hp hB hZ hP t
        (fun e => mem_linkedIn) u).trans (Nat.mul_le_mul (Nat.add_le_add_left (hb u) 2) ?_)
      refine card_le_card fun T hT => ?_
      obtain ⟨h1, h2, e, he, hcr⟩ := mem_activeTouched.1 hT
      obtain ⟨heW, heK⟩ := mem_filter.1 he
      refine mem_filter.2 ⟨mem_activeTouched.2 ⟨h1, h2, e, heW, hcr⟩, ?_⟩
      obtain ⟨v, rfl⟩ := mem_clusters.1 h1
      have he2 := (mem_cluster.1 heK).trans (reachable_ends (ends := ends) (hFU (hWF e heW)))
      have hXU : grownAt ends O σ ε t ⊆ U := grownAt_subset_ufErasure t
      have hx : ∀ x, (LabelledCycles.graph ends U).Reachable u x →
          x ∈ cluster ends (grownAt ends O σ ε t) v →
          cluster ends (grownAt ends O σ ε t) v ⊆ cluster ends U u := fun x hux hx y hy =>
        mem_cluster.2 (hux.trans (((mem_cluster.1 hx).symm.trans (mem_cluster.1 hy)).mono
          (graph_mono hXU)))
      rcases eq_of_crosses hcr with h | h
      · exact hx _ (mem_cluster.1 heK) (h ▸ self_mem_cluster _ _)
      · exact hx _ he2 (h ▸ self_mem_cluster _ _)
    refine (sum_le_sum hstep).trans ?_
    rw [← mul_sum]
    refine Nat.mul_le_mul_left _ ?_
    -- an active cluster lies in one final cluster only
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.2 fun S _ => filter_subset _ _)
    · intro S hS S' hS' hne
      refine disjoint_left.2 fun T hT hT' => hne ?_
      obtain ⟨hT1, hTS⟩ := mem_filter.1 hT
      have hTS' := (mem_filter.1 hT').2
      obtain ⟨v, rfl⟩ := mem_clusters.1 (mem_activeTouched.1 hT1).1
      obtain ⟨u, rfl⟩ := mem_clusters.1 hS
      obtain ⟨u', rfl⟩ := mem_clusters.1 hS'
      have h1 := hTS (self_mem_cluster _ v)
      have h2 := hTS' (self_mem_cluster _ v)
      rw [← cluster_eq_of_mem h1, ← cluster_eq_of_mem h2]
  have hFU' := hFU
  rw [hU, ← grownAt_card] at hFU'
  generalize Fintype.card (E × Bool) = T at hFU'
  have hacts := sum_card_activeTouched_le hs hCz hZ hP hPz T
  refine Nat.le_of_mul_le_mul_left (c := 2) ?_ two_pos
  calc 2 * #(W \ ε) = ∑ _e ∈ W \ ε, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ W \ ε, ∑ t ∈ range T, activity ends O σ ε t e := by
        refine sum_le_sum fun e he => ?_
        obtain ⟨heW, heε⟩ := mem_sdiff.1 he
        exact two_le_sum_activity (σ := σ) (ε := ε) hF hs (hWF e heW) heε (hFU' (hWF e heW))
    _ ≤ ∑ e ∈ W, ∑ t ∈ range T, activity ends O σ ε t e :=
        sum_le_sum_of_subset sdiff_subset
    _ = ∑ t ∈ range T, ∑ e ∈ W, activity ends O σ ε t e := sum_comm
    _ ≤ ∑ t ∈ range T, (2 + b) * #(activeTouched ends O σ ε W t) := sum_le_sum fun t _ => hround t
    _ = (2 + b) * ∑ t ∈ range T, #(activeTouched ends O σ ε W t) := (mul_sum _ _ _).symm
    _ ≤ (2 + b) * (2 * #(Z.filter (z · ≠ 0) \ ε)) := Nat.mul_le_mul_left _ hacts
    _ = 2 * ((2 + b) * #(Z.filter (z · ≠ 0) \ ε)) := by ring

end UnionFind
