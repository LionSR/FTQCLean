/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.UnionFind.Local

/-!
# A sharp connected witness for the failure of the union-find decoder

If the union-find decoder fails, there is a connected set `T` of edges in which the edges that are
neither erased nor errors number at most `2 s + 1`, where `s` is the number of errors of `T` outside
the erasure, and which contains `t` erased edges with `d ≤ t + 2 s + 1`
(`exists_sharp_witness_of_fail`). The witness of `exists_tight_witness_of_fail`
(`FTQCLean/FT/Decoding/UnionFind/Local.lean`) has up to `9 (t + s)` further edges. The size of the
witness determines the threshold that a union bound gives.

## The argument

Contract the clusters after some round of growth. The linked edges of the failing cycle together
with the edge `e₀` that closes the cycle form a graph with at most one cycle, and no inactive
cluster is left by exactly one of them. A graph with at most one cycle has average degree at most
two, so the active clusters are left by at most two edges on average (`sum_activity_insert_le`).
Each of them is left by an error of `T`. Now sum over the rounds: every completed edge collects
activity `2`, and every error at most `2`.

If there are open vertices, the open clusters have to be counted too. The bound holds because the
failing cycle passes through an open vertex. This is the hypothesis `hopen`: a cycle that avoids the
open vertices is a stabilizer. It holds for planar codes and their detector graphs.
-/

open Finset Peeling

namespace UnionFind

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

/-! ### Edges and open clusters -/

section Open

open Classical in
/-- The number of clusters with open vertices at the ends of the edge `e`. -/
noncomputable def openEnds (ends : E → V × V) (O : V → Prop) (X : Finset E) (e : E) : ℕ :=
  #(({cluster ends X (ends e).1, cluster ends X (ends e).2} : Finset (Finset V)).filter
    fun S => ∃ v ∈ S, O v)

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem crosses_fst {X : Finset E} {e : E} (h : (ends e).2 ∉ cluster ends X (ends e).1) :
    Crosses ends (cluster ends X (ends e).1) e := fun h' => h (h'.1 (self_mem_cluster _ _))

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem crosses_snd {X : Finset E} {e : E} (h : (ends e).2 ∉ cluster ends X (ends e).1) :
    Crosses ends (cluster ends X (ends e).2) e := fun h' => h (by
  have h1 := h'.2 (self_mem_cluster _ _)
  rw [cluster_eq_of_mem h1]; exact self_mem_cluster _ _)

omit [DecidablePred O] [Fintype E] [DecidableEq E] in
theorem openEnds_eq_zero {X : Finset E} {e : E} : openEnds ends O X e = 0 ↔
    (∀ v ∈ cluster ends X (ends e).1, ¬ O v) ∧ ∀ v ∈ cluster ends X (ends e).2, ¬ O v := by
  classical
  unfold openEnds
  rw [card_eq_zero, filter_eq_empty_iff]
  simp

omit [Fintype E] [DecidableEq E] [DecidablePred O] in
/-- Every edge between different clusters leaves two clusters. -/
theorem sum_crosses_add_openEnds {X Y : Finset E}
    (hY : ∀ e ∈ Y, (ends e).2 ∉ cluster ends X (ends e).1) :
    ∑ S ∈ touched ends O X Y, #(Y.filter (Crosses ends S)) + ∑ e ∈ Y, openEnds ends O X e =
      2 * #Y := by
  classical
  have hdeg : ∀ e ∈ Y, #((touched ends O X Y).filter fun S => Crosses ends S e) +
      openEnds ends O X e = 2 := by
    intro e he
    have h1 : (touched ends O X Y).filter (fun S => Crosses ends S e) =
        ({cluster ends X (ends e).1, cluster ends X (ends e).2} : Finset (Finset V)).filter
          fun S => ¬ ∃ v ∈ S, O v := by
      ext S
      simp only [mem_filter, mem_touched]
      constructor
      · rintro ⟨⟨⟨v, rfl⟩, h2, -⟩, h3⟩
        exact ⟨by simpa using eq_of_crosses h3, fun ⟨w, hw, hO⟩ => h2 w hw hO⟩
      · rintro ⟨h2, h3⟩
        push Not at h3
        simp only [mem_insert, mem_singleton] at h2
        rcases h2 with rfl | rfl
        · exact ⟨⟨⟨_, rfl⟩, h3, e, he, crosses_fst (hY e he)⟩, crosses_fst (hY e he)⟩
        · exact ⟨⟨⟨_, rfl⟩, h3, e, he, crosses_snd (hY e he)⟩, crosses_snd (hY e he)⟩
    have h2 : openEnds ends O X e =
        #(({cluster ends X (ends e).1, cluster ends X (ends e).2} : Finset (Finset V)).filter
          fun S => ∃ v ∈ S, O v) := by unfold openEnds; congr!
    rw [h1, h2, add_comm, card_filter_add_card_filter_not, card_pair]
    exact fun h => hY e he (h ▸ self_mem_cluster _ _)
  have h1 : ∑ S ∈ touched ends O X Y, #(Y.filter (Crosses ends S)) =
      ∑ e ∈ Y, #((touched ends O X Y).filter fun S => Crosses ends S e) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
  rw [h1, ← sum_add_distrib, sum_congr rfl hdeg, sum_const, smul_eq_mul, mul_comm]

omit [DecidablePred O] in
/-- **A graph with one cycle has average degree at most two.** Let `Y₀` be a set of edges of the
forest `F` between different clusters and `e₀` one more such edge. If there are no open vertices, or
the edges end at least twice in open clusters, then the clusters without open vertices are left by
at most two edges on average. -/
theorem sum_crosses_insert_le [DecidablePred O] {F X Y₀ : Finset E} {e₀ : E}
    (hF : IsForest ends O F) (hs : Spans ends O X (F ∩ X)) (hY₀F : Y₀ ⊆ F) (he₀ : e₀ ∉ Y₀)
    (hY : ∀ e ∈ insert e₀ Y₀, (ends e).2 ∉ cluster ends X (ends e).1)
    (ho : (∀ v, ¬ O v) ∨ 2 ≤ ∑ e ∈ insert e₀ Y₀, openEnds ends O X e) :
    ∑ S ∈ touched ends O X (insert e₀ Y₀), #((insert e₀ Y₀).filter (Crosses ends S)) ≤
      2 * #(touched ends O X (insert e₀ Y₀)) := by
  classical
  set Y := insert e₀ Y₀ with hYdef
  set T := touched ends O X Y with hT
  have hsum := sum_crosses_add_openEnds (O := O) hY
  rw [← hT] at hsum
  have hcard : #Y = #Y₀ + 1 := card_insert_of_notMem he₀
  have hY₀ne : ∀ e ∈ Y₀, (ends e).2 ∉ cluster ends X (ends e).1 := fun e he =>
    hY e (mem_insert_of_mem he)
  have hT0 : touched ends O X Y₀ ⊆ T := fun S hS => by
    obtain ⟨h1, h2, e, he, h3⟩ := mem_touched.1 hS
    exact mem_touched.2 ⟨h1, h2, e, mem_insert_of_mem he, h3⟩
  rcases ho with ho | ho
  · -- one parity is redundant
    have hoe : ∀ e, openEnds ends O X e = 0 := fun e =>
      openEnds_eq_zero.2 ⟨fun v _ => ho v, fun v _ => ho v⟩
    have he₀Y : e₀ ∈ Y := mem_insert_self _ _
    have hA : cluster ends X (ends e₀).1 ∈ T :=
      mem_touched.2 ⟨⟨_, rfl⟩, fun v _ => ho v, e₀, he₀Y, crosses_fst (hY e₀ he₀Y)⟩
    have h1 : #Y₀ ≤ #(T.erase (cluster ends X (ends e₀).1)) := by
      refine card_le_card_of_determines hF hs hY₀F hY₀ne fun c hc hR S hS => ?_
      by_cases hSA : S = cluster ends X (ends e₀).1
      swap
      · exact hR S (mem_erase.2 ⟨hSA, hT0 hS⟩)
      subst hSA
      have hbd : ∀ S ∈ T, ∑ v ∈ S, bd ends c v = ∑ e with Crosses ends S e, c e := by
        intro S _
        rw [← sum_relBd_eq (O := O) fun v _ => ho v]
        exact sum_congr rfl fun v _ => by
          rw [relBd_eq_ite (O := O) c, ite_eq_right (ho v)]
      have htot : ∑ S ∈ T, ∑ v ∈ S, bd ends c v = 0 := by
        rw [sum_congr rfl hbd]
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_eq_zero fun e _ => ?_
        rw [← sum_filter, sum_const]
        by_cases he : e ∈ Y₀
        · have h2 : #(T.filter fun S => Crosses ends S e) = 2 := by
            have h3 : T.filter (fun S => Crosses ends S e) =
                {cluster ends X (ends e).1, cluster ends X (ends e).2} := by
              ext S
              simp only [mem_filter, hT, mem_touched, mem_insert, mem_singleton]
              constructor
              · rintro ⟨⟨⟨v, rfl⟩, -, -⟩, h3⟩
                exact eq_of_crosses h3
              · have heY : e ∈ Y := mem_insert_of_mem he
                rintro (rfl | rfl)
                · exact ⟨⟨⟨_, rfl⟩, fun v _ => ho v, e, heY, crosses_fst (hY e heY)⟩,
                    crosses_fst (hY e heY)⟩
                · exact ⟨⟨⟨_, rfl⟩, fun v _ => ho v, e, heY, crosses_snd (hY e heY)⟩,
                    crosses_snd (hY e heY)⟩
            rw [h3, card_pair fun h => hY₀ne e he (by rw [h]; exact self_mem_cluster _ _)]
          rw [h2, two_nsmul, F2.add_self]
        · rw [hc e he, smul_zero]
      rw [← add_sum_erase _ _ hA, sum_eq_zero hR, add_zero] at htot
      exact htot
    have h2 := card_erase_add_one hA
    rw [sum_eq_zero fun e _ => hoe e] at hsum
    omega
  · have h1 := (card_le_card_touched hF hs hY₀F hY₀ne).trans (card_le_card hT0)
    omega

end Open

/-! ### One round -/

section Round

variable {z : E → F2} {ε F : Finset E} {C p : E → F2} {P : E → Prop} {Z : Finset E} {e₀ : E}
  {X : Finset E}

omit [Fintype V] in
/-- The fundamental cycle is a relative cycle. -/
theorem relBd_cycle (hrel : relBd ends O p = relBd ends O (Pi.single e₀ 1)) :
    relBd ends O (Pi.single e₀ (1 : F2) + p) = 0 := by
  rw [map_add, hrel, F2.vec_add_self]

omit [Fintype V] in
/-- A cluster without open vertices is left by an even number of edges of the fundamental cycle. -/
theorem even_card_cycle_crosses (hp : p ∈ supp F) (he₀ : e₀ ∉ F)
    (hrel : relBd ends O p = relBd ends O (Pi.single e₀ 1)) {N : Finset V}
    (hN : ∀ w ∈ N, ¬ O w) : Even #((cycleEdges p e₀).filter (Crosses ends N)) := by
  have h1 : ∑ w ∈ N, relBd ends O (Pi.single e₀ (1 : F2) + p) w = 0 := by
    rw [relBd_cycle hrel]; simp
  rw [sum_relBd_eq hN] at h1
  have h2 : ∑ e with Crosses ends N e, (Pi.single e₀ (1 : F2) + p : E → F2) e =
      ((#((cycleEdges p e₀).filter (Crosses ends N)) : ℕ) : F2) := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    symm
    refine sum_subset_zero_on_sdiff (fun e he => ?_) (fun e he => ?_) (fun e he => ?_)
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2⟩
    · obtain ⟨h3, h4⟩ := mem_sdiff.1 he
      by_contra h
      exact h4 (mem_filter.2 ⟨(mem_cycleEdges_iff hp he₀).2 h, (mem_filter.1 h3).2⟩)
    · rw [F2.eq_one_of_ne_zero ((mem_cycleEdges_iff hp he₀).1 (mem_filter.1 he).1), Nat.cast_one]
  rw [h2] at h1
  exact (ZMod.natCast_eq_zero_iff_even).1 h1

/-- **A cycle through an open vertex ends at least twice in open clusters**, unless it lies in one
cluster. -/
theorem two_le_sum_openEnds (hF : IsForest ends O F) (hp : p ∈ supp F) (he₀ : e₀ ∉ F)
    (hrel : relBd ends O p = relBd ends O (Pi.single e₀ 1))
    (hloop : (ends e₀).2 ∉ cluster ends X (ends e₀).1) {g : E} (hg : g ∈ cycleEdges p e₀) {v : V}
    (hv : O v) (hgv : Inc ends g v) :
    2 ≤ ∑ e ∈ (cycleEdges p e₀).filter fun e => (ends e).2 ∉ cluster ends X (ends e).1,
      openEnds ends O X e := by
  classical
  set Y := (cycleEdges p e₀).filter fun e => (ends e).2 ∉ cluster ends X (ends e).1 with hYdef
  have hYne : ∀ e ∈ Y, (ends e).2 ∉ cluster ends X (ends e).1 := fun e he => (mem_filter.1 he).2
  -- the sum is even
  have heven : Even (∑ e ∈ Y, openEnds ends O X e) := by
    have h1 := sum_crosses_add_openEnds (O := O) hYne
    have h2 : Even (∑ S ∈ touched ends O X Y, #(Y.filter (Crosses ends S))) := by
      refine Finset.even_sum _ fun S hS => ?_
      obtain ⟨⟨u, rfl⟩, hN, -⟩ := mem_touched.1 hS
      have h3 : Y.filter (Crosses ends (cluster ends X u)) =
          (cycleEdges p e₀).filter (Crosses ends (cluster ends X u)) := by
        ext e
        simp only [hYdef, mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, notMem_cluster_of_crosses h.2⟩, h.2⟩⟩
      rw [h3]
      exact even_card_cycle_crosses hp he₀ hrel hN
    exact (Nat.even_add.1 (h1 ▸ even_two_mul _)).1 h2
  -- some edge of the cycle leaves an open cluster
  have hpos : 0 < ∑ e ∈ Y, openEnds ends O X e := by
    by_contra hno
    have h0 : ∀ e ∈ Y, openEnds ends O X e = 0 := sum_eq_zero_iff.1 (by omega)
    set N := cluster ends X v
    set x : E → F2 := Pi.single e₀ (1 : F2) + p with hx
    have hin : ∀ e, x e ≠ 0 → ((ends e).1 ∈ N ↔ (ends e).2 ∈ N) := by
      intro e he
      by_contra hcr
      have heY : e ∈ Y := mem_filter.2 ⟨(mem_cycleEdges_iff hp he₀).2 he,
        notMem_cluster_of_crosses (v := v) hcr⟩
      obtain ⟨h1, h2⟩ := openEnds_eq_zero.1 (h0 e heY)
      rcases eq_of_crosses (v := v) hcr with h | h
      · exact h1 v (h ▸ self_mem_cluster _ _) hv
      · exact h2 v (h ▸ self_mem_cluster _ _) hv
    set A := univ.filter fun e => (ends e).1 ∈ N ∧ (ends e).2 ∈ N with hA
    have hy : relBd ends O (A.piecewise x 0) = 0 := by
      funext w
      by_cases hw : w ∈ N
      · rw [relBd_piecewise_of_mem, relBd_cycle hrel]
        intro e he hinc
        rw [hA, mem_filter]
        rcases hinc with h | h
        · exact ⟨mem_univ _, h ▸ hw, (hin e he).1 (h ▸ hw)⟩
        · exact ⟨mem_univ _, (hin e he).2 (h ▸ hw), h ▸ hw⟩
      · rw [relBd_piecewise_of_notMem, Pi.zero_apply]
        intro e he hinc h
        rw [hA, mem_filter] at h
        rcases hinc with h' | h'
        · exact hw (h' ▸ h.2.1)
        · exact hw (h' ▸ h.2.2)
    have he₀A : e₀ ∉ A := fun h => by
      obtain ⟨-, h1, h2⟩ := mem_filter.1 h
      refine hloop ?_
      rw [cluster_eq_of_mem h1]
      exact h2
    have hyF : (A.piecewise x 0 : E → F2) ∈ supp F := by
      intro e he
      by_cases heA : e ∈ A
      · have : e ≠ e₀ := fun h => he₀A (h ▸ heA)
        simp [heA, hx, this, hp e he]
      · simp [heA]
    have hy0 := congrFun (hF _ hyF hy) g
    have hgx := (mem_cycleEdges_iff hp he₀).1 hg
    have hgA : g ∈ A := by
      have hvN : v ∈ N := self_mem_cluster _ _
      rw [hA, mem_filter]
      rcases hgv with h | h
      · exact ⟨mem_univ _, h ▸ hvN, (hin g hgx).1 (h ▸ hvN)⟩
      · exact ⟨mem_univ _, (hin g hgx).2 (h ▸ hvN), h ▸ hvN⟩
    rw [piecewise_eq_of_mem _ _ _ hgA] at hy0
    exact hgx hy0
  obtain ⟨k, hk⟩ := heven
  omega

/-- **One round.** The linked edges of `Z` together with `e₀` collect activity at most `2` for each
active cluster they leave. -/
theorem sum_activity_insert_le (hF : IsForest ends O F)
    (hs : ∀ t, Spans ends O (grownAt ends O (relBd ends O z) ε t)
      (F ∩ grownAt ends O (relBd ends O z) ε t))
    (hC : C ∈ supp F) (hCz : relBd ends O C = relBd ends O z) (hp : p ∈ supp F) (he₀ : e₀ ∉ F)
    (hrel : relBd ends O p = relBd ends O (Pi.single e₀ 1))
    (hZ : IsUnionOfComponents ends O P Z)
    (hP : ∀ e, Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e → P e)
    (hGZ : ∀ e ∈ cycleEdges p e₀, e ∈ Z)
    (hopen : (∀ v, ¬ O v) ∨ ∃ g ∈ cycleEdges p e₀, ∃ v, O v ∧ Inc ends g v) (t : ℕ) :
    ∑ e ∈ insert e₀ (linkedIn ends O z ε F C p Z), activity ends O (relBd ends O z) ε t e ≤
      2 * #(activeTouched ends O (relBd ends O z) ε
        (insert e₀ (linkedIn ends O z ε F C p Z)) t) := by
  classical
  set σ := relBd ends O z with hσ
  set X := grownAt ends O σ ε t with hX
  set W := linkedIn ends O z ε F C p Z with hW
  set W' := insert e₀ W with hW'
  have hWF : W ⊆ F := fun e he => (mem_linkedIn.1 he).2.mem_forest hC hp
  have hpW : ∀ e, p e ≠ 0 → e ∈ W := fun e he =>
    mem_linkedIn.2 ⟨hGZ e (mem_cycleEdges.2 (Or.inr he)), .base he⟩
  have hGW : cycleEdges p e₀ ⊆ W' := fun e he => by
    rcases mem_cycleEdges.1 he with rfl | he
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (hpW e he)
  set Y := W'.filter fun e => (ends e).2 ∉ cluster ends X (ends e).1 with hYdef
  have hYne : ∀ e ∈ Y, (ends e).2 ∉ cluster ends X (ends e).1 := fun e he => (mem_filter.1 he).2
  have hfil : ∀ S ∈ clusters ends X, Y.filter (Crosses ends S) = W'.filter (Crosses ends S) := by
    intro S hS
    obtain ⟨v, rfl⟩ := mem_clusters.1 hS
    ext e
    simp only [hYdef, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, notMem_cluster_of_crosses h.2⟩, h.2⟩⟩
  have hset : activeTouched ends O σ ε W' t = (touched ends O X Y).filter (IsActive O σ) := by
    ext S
    simp only [activeTouched, mem_filter, mem_touched, ← mem_clusters]
    constructor
    · rintro ⟨h1, h2, e, he, hcr⟩
      have := (Finset.ext_iff.1 (hfil S h1) e).2 (mem_filter.2 ⟨he, hcr⟩)
      exact ⟨⟨h1, h2.1, e, (mem_filter.1 this).1, hcr⟩, h2⟩
    · rintro ⟨⟨h1, -, e, he, hcr⟩, h2⟩
      exact ⟨h1, h2, e, (mem_filter.1 he).1, hcr⟩
  -- the average degree
  have hall : ∑ S ∈ touched ends O X Y, #(Y.filter (Crosses ends S)) ≤
      2 * #(touched ends O X Y) := by
    by_cases hloop : (ends e₀).2 ∈ cluster ends X (ends e₀).1
    · refine (sum_degree_le X Y).trans (Nat.mul_le_mul_left 2
        (card_le_card_touched hF (hs t) (fun e he => ?_) hYne))
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      rcases mem_insert.1 h1 with rfl | h1
      · exact absurd hloop h2
      · exact hWF h1
    · have hYins : Y = insert e₀ (W.filter fun e => (ends e).2 ∉ cluster ends X (ends e).1) := by
        rw [hYdef, hW', filter_insert, ite_eq_left hloop]
      have hGY : (cycleEdges p e₀).filter (fun e => (ends e).2 ∉ cluster ends X (ends e).1) ⊆ Y :=
        filter_subset_filter _ hGW
      have ho : (∀ v, ¬ O v) ∨ 2 ≤ ∑ e ∈ Y, openEnds ends O X e := by
        refine hopen.imp id fun ⟨g, hg, v, hv, hgv⟩ => ?_
        exact (two_le_sum_openEnds hF hp he₀ hrel hloop hg hv hgv).trans
          (sum_le_sum_of_subset hGY)
      rw [hYins] at ho hYne ⊢
      exact sum_crosses_insert_le hF (hs t) ((filter_subset _ _).trans hWF)
        (fun h => he₀ (hWF (mem_filter.1 h).1)) hYne ho
  -- inactive clusters are left by at least two edges
  have hdeg : ∀ S ∈ touched ends O X Y, ¬ IsActive O σ S → 2 ≤ #(Y.filter (Crosses ends S)) := by
    intro S hS hin
    obtain ⟨⟨v, rfl⟩, hN, f, hf, hfN⟩ := mem_touched.1 hS
    have hmem : ∀ e ∈ W', Crosses ends (cluster ends X v) e →
        e ∈ Y.filter (Crosses ends (cluster ends X v)) := fun e he hcr =>
      mem_filter.2 ⟨mem_filter.2 ⟨he, notMem_cluster_of_crosses hcr⟩, hcr⟩
    by_cases h2 : ∑ w ∈ cluster ends X v, relBd ends O p w = 0
    · have h1 : ∑ w ∈ cluster ends X v, relBd ends O C w = 0 := by
        rw [hCz]
        by_contra h
        exact hin ⟨hN, F2.eq_one_of_ne_zero h⟩
      rcases mem_insert.1 (mem_filter.1 hf).1 with rfl | hfW
      · exfalso
        rw [hrel, sum_relBd_eq hN, sum_eq_single_of_mem f (mem_filter.2 ⟨mem_univ _, hfN⟩)
          fun b _ hb => by simp [hb]] at h2
        simp at h2
      obtain ⟨hfZ, hfl⟩ := mem_linkedIn.1 hfW
      obtain ⟨g, hgf, hgl, hgN⟩ := hfl.exists_ne grownAt_mono hF hN h1 h2 hfN
      have hgZ := mem_component_of_crosses hs hZ hP hN hfl hgl hfN hgN hfZ
      exact one_lt_card.2 ⟨f, hmem f (mem_filter.1 hf).1 hfN, g,
        hmem g (mem_insert_of_mem (mem_linkedIn.2 ⟨hgZ, hgl⟩)) hgN, hgf.symm⟩
    · have h3 := h2
      rw [sum_relBd_eq hN] at h3
      obtain ⟨g, hg, hpg⟩ := exists_ne_zero_of_sum_ne_zero h3
      rw [hrel, sum_relBd_eq hN] at h2
      obtain ⟨e, he, hee⟩ := exists_ne_zero_of_sum_ne_zero h2
      obtain rfl : e = e₀ := by
        by_contra h
        exact hee (by simp [h])
      refine one_lt_card.2 ⟨e, hmem e (mem_insert_self _ _) (mem_filter.1 he).2, g,
        hmem g (mem_insert_of_mem (hpW g hpg)) (mem_filter.1 hg).2, ?_⟩
      rintro rfl
      exact hpg (hp _ he₀)
  rw [sum_activity_eq, hset]
  set 𝒮 := touched ends O X Y with h𝒮
  set 𝒜 := 𝒮.filter (IsActive O σ) with h𝒜
  set ℐ := 𝒮.filter fun S => ¬ IsActive O σ S with hℐ
  have h1 : ∑ S ∈ 𝒜, #(W'.filter (Crosses ends S)) = ∑ S ∈ 𝒜, #(Y.filter (Crosses ends S)) :=
    sum_congr rfl fun S hS => by
      rw [hfil S (mem_clusters.2 (mem_touched.1 (mem_filter.1 hS).1).1)]
  have h2 : ∑ S ∈ 𝒜, #(Y.filter (Crosses ends S)) + ∑ S ∈ ℐ, #(Y.filter (Crosses ends S)) =
      ∑ S ∈ 𝒮, #(Y.filter (Crosses ends S)) := sum_filter_add_sum_filter_not _ _ _
  have h3 : #𝒜 + #ℐ = #𝒮 := card_filter_add_card_filter_not _
  have h4 : 2 * #ℐ ≤ ∑ S ∈ ℐ, #(Y.filter (Crosses ends S)) := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun S hS => hdeg S (mem_filter.1 hS).1 (mem_filter.1 hS).2
  refine (le_of_eq ?_).trans (by omega : ∑ S ∈ 𝒜, #(Y.filter (Crosses ends S)) ≤ 2 * #𝒜)
  rw [← h1]

end Round

/-! ### All rounds -/

section Total

variable {z : E → F2} {ε F : Finset E} {C p : E → F2} {P : E → Prop} {Z : Finset E} {e₀ : E}

/-- **An edge of the growth forest collects one unit of activity for each half grown.** -/
theorem halfCount_le_sum_activity {σ : V → F2} (hF : IsForest ends O F)
    (hs : ∀ t, Spans ends O (grownAt ends O σ ε t) (F ∩ grownAt ends O σ ε t)) {e : E}
    (heF : e ∈ F) (heε : e ∉ ε) (T : ℕ) :
    halfCount ends O σ ε T e ≤ ∑ t ∈ range T, activity ends O σ ε t e := by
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

variable (ends O) in
/-- The number of halves of the edge `e` that are not grown when the growth stops. -/
noncomputable def ungrownHalves (σ : V → F2) (ε : Finset E) (e : E) : ℕ :=
  2 - halfCount ends O σ ε (Fintype.card (E × Bool)) e

omit [DecidableEq V] [DecidablePred O] in
theorem ungrownHalves_le_two (σ : V → F2) (e : E) : ungrownHalves ends O σ ε e ≤ 2 :=
  Nat.sub_le _ _

omit [DecidableEq V] [DecidablePred O] in
theorem ungrownHalves_eq_zero_iff {σ : V → F2} {e : E} :
    ungrownHalves ends O σ ε e = 0 ↔ e ∈ ufErasure ends O σ ε := by
  rw [← grownAt_card, ← halfCount_eq_two_iff]
  have := halfCount_le_two (ends := ends) (O := O) (σ := σ) (ε := ε) (Fintype.card (E × Bool)) e
  unfold ungrownHalves
  omega

/-- **The sharp count in half-edges.** The forest `F` may contain edges of a set `X` that are
neither grown nor errors, and `B` is a set of errors among the linked edges. Each half of an edge of
`X` that is not grown costs half an edge, and each half of an edge of `B` that is not grown saves
half an edge. -/
theorem card_insert_linked_half_le {X B : Finset E} (hF : IsForest ends O F)
    (hFU : ∀ e ∈ F, z e = 0 → e ∈ ufErasure ends O (relBd ends O z) ε ∨ e ∈ X)
    (hB : ∀ e ∈ B, z e ≠ 0) (hBε : ∀ e ∈ B, e ∉ ε)
    (hBW : B ⊆ insert e₀ (linkedIn ends O z ε F C p Z))
    (hs : ∀ t, Spans ends O (grownAt ends O (relBd ends O z) ε t)
      (F ∩ grownAt ends O (relBd ends O z) ε t))
    (hC : C ∈ supp F) (hCz : relBd ends O C = relBd ends O z) (hp : p ∈ supp F) (he₀ : e₀ ∉ F)
    (hrel : relBd ends O p = relBd ends O (Pi.single e₀ 1))
    (hZ : IsUnionOfComponents ends O P Z)
    (hP : ∀ e, Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e → P e)
    (hPz : ∀ e, z e ≠ 0 → P e) (hGZ : ∀ e ∈ cycleEdges p e₀, e ∈ Z)
    (hopen : (∀ v, ¬ O v) ∨ ∃ g ∈ cycleEdges p e₀, ∃ v, O v ∧ Inc ends g v) :
    2 * #((insert e₀ (linkedIn ends O z ε F C p Z)) \ ε) +
        ∑ e ∈ B, ungrownHalves ends O (relBd ends O z) ε e ≤
      4 * #(Z.filter (z · ≠ 0) \ ε) + 2 +
        ∑ e ∈ X, ungrownHalves ends O (relBd ends O z) ε e := by
  classical
  unfold ungrownHalves
  rw [← grownAt_card] at hFU
  generalize Fintype.card (E × Bool) = T at hFU ⊢
  set σ := relBd ends O z with hσ
  set W := linkedIn ends O z ε F C p Z with hW
  set W' := insert e₀ W with hW'
  set A : E → ℕ := fun e => ∑ t ∈ range T, activity ends O σ ε t e with hA
  have hA2 : ∀ e, A e ≤ 2 := fun e => (sum_activity_le T e).trans (halfCount_le_two T e)
  set M := Z.filter (z · ≠ 0) \ ε with hM
  -- every active cluster left by `W'` is left by an error of `Z`
  have hact : ∀ t, #(activeTouched ends O σ ε W' t) ≤
      ∑ e ∈ Z.filter (z · ≠ 0), activity ends O σ ε t e := by
    intro t
    rw [sum_activity_eq]
    have hmem : ∀ S ∈ activeTouched ends O σ ε W' t,
        S ∈ activeTouched ends O σ ε (Z.filter (z · ≠ 0)) t := by
      intro S hS
      obtain ⟨hS, hact, f, hf, hfN⟩ := mem_filter.1 hS
      obtain ⟨v, rfl⟩ := mem_clusters.1 hS
      obtain ⟨g, hgZ, hgl, hgN⟩ : ∃ g ∈ Z, Linked ends O (grownAt ends O σ ε) F C p g ∧
          Crosses ends (cluster ends (grownAt ends O σ ε t) v) g := by
        rcases mem_insert.1 hf with rfl | hf
        · by_contra hno
          push Not at hno
          have h1 : ∑ w ∈ cluster ends (grownAt ends O σ ε t) v, relBd ends O p w = 0 := by
            rw [sum_relBd_eq hact.1]
            refine sum_eq_zero fun e he => ?_
            by_contra h
            exact hno e (hGZ e (mem_cycleEdges.2 (Or.inr h))) (.base h) (mem_filter.1 he).2
          rw [hrel, sum_relBd_eq hact.1, sum_eq_single_of_mem f (mem_filter.2 ⟨mem_univ _, hfN⟩)
            fun b _ hb => by simp [hb]] at h1
          simp at h1
        · exact ⟨f, (mem_linkedIn.1 hf).1, (mem_linkedIn.1 hf).2, hfN⟩
      obtain ⟨e, heZ, hze, hcr⟩ := exists_error_of_active hs hZ hP hPz hCz hact hgl hgN hgZ
      exact mem_filter.2 ⟨hS, hact, e, mem_filter.2 ⟨heZ, hze⟩, hcr⟩
    calc #(activeTouched ends O σ ε W' t)
        ≤ #(activeTouched ends O σ ε (Z.filter (z · ≠ 0)) t) := card_le_card hmem
      _ = ∑ S ∈ activeTouched ends O σ ε (Z.filter (z · ≠ 0)) t, 1 := by simp
      _ ≤ _ := by
          refine sum_le_sum fun S hS => ?_
          obtain ⟨-, -, e, he, hcr⟩ := mem_filter.1 hS
          exact card_pos.2 ⟨e, mem_filter.2 ⟨he, hcr⟩⟩
  have htotal : ∑ e ∈ W', A e ≤ 2 * ∑ e ∈ Z.filter (z · ≠ 0), A e := by
    have h1 : ∑ e ∈ W', A e = ∑ t ∈ range T, ∑ e ∈ W', activity ends O σ ε t e := sum_comm
    have h2 : ∑ e ∈ Z.filter (z · ≠ 0), A e =
        ∑ t ∈ range T, ∑ e ∈ Z.filter (z · ≠ 0), activity ends O σ ε t e := sum_comm
    rw [h1, h2, mul_sum]
    exact sum_le_sum fun t _ => (sum_activity_insert_le hF hs hC hCz hp he₀ hrel hZ hP hGZ hopen
      t).trans (Nat.mul_le_mul_left 2 (hact t))
  -- completed edges
  set u : E → ℕ := fun e => 2 - halfCount ends O σ ε T e with hu
  set N := ((W' \ ε).filter (z · = 0)).erase e₀ with hN
  have hN2 : 2 * #N ≤ ∑ e ∈ N, A e + ∑ e ∈ X, u e := by
    have h1 : ∀ e ∈ N, 2 ≤ A e + if e ∈ X then u e else 0 := by
      intro e he
      obtain ⟨hne, he⟩ := mem_erase.1 he
      obtain ⟨he, hze⟩ := mem_filter.1 he
      obtain ⟨heW, heε⟩ := mem_sdiff.1 he
      have heF : e ∈ F := (mem_linkedIn.1 ((mem_insert.1 heW).resolve_left hne)).2.mem_forest hC hp
      have h2 := halfCount_le_sum_activity (σ := σ) (ε := ε) hF hs heF heε T
      split_ifs with heX
      · simp only [hA, hu]
        omega
      · have h3 := halfCount_eq_two_iff.2 ((hFU e heF hze).resolve_right heX)
        simp only [hA]
        omega
    have h2 := sum_le_sum h1
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm, ← sum_filter] at h2
    exact h2.trans (Nat.add_le_add_left (sum_le_sum_of_subset fun e he => (mem_filter.1 he).2) _)
  -- bookkeeping
  have hWZ : W' ⊆ Z := fun e he => by
    rcases mem_insert.1 he with rfl | he
    · exact hGZ _ (mem_cycleEdges.2 (Or.inl rfl))
    · exact (mem_linkedIn.1 he).1
  have hWM : (W' \ ε).filter (z · ≠ 0) ⊆ M := fun e he => by
    obtain ⟨he, hze⟩ := mem_filter.1 he
    obtain ⟨heW, heε⟩ := mem_sdiff.1 he
    exact mem_sdiff.2 ⟨mem_filter.2 ⟨hWZ heW, hze⟩, heε⟩
  have h1 : ∑ e ∈ Z.filter (z · ≠ 0), A e = ∑ e ∈ M, A e := by
    refine (sum_subset sdiff_subset fun e he he' => sum_activity_eq_zero T ?_).symm
    by_contra h
    exact he' (mem_sdiff.2 ⟨he, h⟩)
  have h2 : ∑ e ∈ N, A e + ∑ e ∈ (W' \ ε).filter (z · ≠ 0), A e ≤ ∑ e ∈ W', A e := by
    have h3 : ∑ e ∈ N, A e ≤ ∑ e ∈ (W' \ ε).filter (z · = 0), A e :=
      sum_le_sum_of_subset (erase_subset _ _)
    have h4 : ∑ e ∈ (W' \ ε).filter (z · = 0), A e + ∑ e ∈ (W' \ ε).filter (z · ≠ 0), A e =
        ∑ e ∈ W' \ ε, A e := sum_filter_add_sum_filter_not _ _ _
    have h5 : ∑ e ∈ W' \ ε, A e ≤ ∑ e ∈ W', A e := sum_le_sum_of_subset sdiff_subset
    omega
  have h3 : ∑ e ∈ M \ (W' \ ε).filter (z · ≠ 0), A e + ∑ e ∈ (W' \ ε).filter (z · ≠ 0), A e =
      ∑ e ∈ M, A e := sum_sdiff hWM
  have h4 : ∑ e ∈ M \ (W' \ ε).filter (z · ≠ 0), A e ≤
      #(M \ (W' \ ε).filter (z · ≠ 0)) * 2 := sum_le_card_nsmul _ _ 2 fun e _ => hA2 e
  have hBE : B ⊆ (W' \ ε).filter (z · ≠ 0) := fun e he =>
    mem_filter.2 ⟨mem_sdiff.2 ⟨hBW he, hBε e he⟩, hB e he⟩
  have hAu : ∀ e, A e + u e ≤ 2 := fun e => by
    have h5 := sum_activity_le (ends := ends) (O := O) (σ := σ) (ε := ε) T e
    have h6 := halfCount_le_two (ends := ends) (O := O) (σ := σ) (ε := ε) T e
    simp only [hA, hu]
    omega
  have h5 : ∑ e ∈ (W' \ ε).filter (z · ≠ 0), A e + ∑ e ∈ B, u e ≤
      #((W' \ ε).filter (z · ≠ 0)) * 2 := by
    refine (Nat.add_le_add_left (sum_le_sum_of_subset hBE) _).trans ?_
    rw [← sum_add_distrib]
    exact sum_le_card_nsmul _ _ 2 fun e _ => hAu e
  have h6 : #((W' \ ε).filter (z · = 0)) + #((W' \ ε).filter (z · ≠ 0)) = #(W' \ ε) :=
    card_filter_add_card_filter_not _
  have h7 := card_sdiff_add_card_eq_card hWM
  have h8 : #((W' \ ε).filter (z · = 0)) ≤ #N + 1 := by
    rw [hN]
    exact Nat.sub_le_iff_le_add.1 pred_card_le_card_erase
  change 2 * #(W' \ ε) + ∑ e ∈ B, u e ≤ 4 * #M + 2 + ∑ e ∈ X, u e
  omega

/-- **The sharp count.** The linked edges of `Z` together with `e₀`, outside the erasure and without
`e₀` if it is no error, number at most twice the errors of `Z` outside the erasure. The errors among
them are included. -/
theorem card_insert_linked_le (hF : IsForest ends O F)
    (hFU : ∀ e ∈ F, z e = 0 → e ∈ ufErasure ends O (relBd ends O z) ε)
    (hs : ∀ t, Spans ends O (grownAt ends O (relBd ends O z) ε t)
      (F ∩ grownAt ends O (relBd ends O z) ε t))
    (hC : C ∈ supp F) (hCz : relBd ends O C = relBd ends O z) (hp : p ∈ supp F) (he₀ : e₀ ∉ F)
    (hrel : relBd ends O p = relBd ends O (Pi.single e₀ 1))
    (hZ : IsUnionOfComponents ends O P Z)
    (hP : ∀ e, Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e → P e)
    (hPz : ∀ e, z e ≠ 0 → P e) (hGZ : ∀ e ∈ cycleEdges p e₀, e ∈ Z)
    (hopen : (∀ v, ¬ O v) ∨ ∃ g ∈ cycleEdges p e₀, ∃ v, O v ∧ Inc ends g v) :
    #((insert e₀ (linkedIn ends O z ε F C p Z)) \ ε) ≤ 2 * #(Z.filter (z · ≠ 0) \ ε) + 1 := by
  have h := card_insert_linked_half_le (X := ∅) (B := ∅) hF (fun e he hz => Or.inl (hFU e he hz))
    (by simp) (by simp) (empty_subset _) hs hC hCz hp he₀ hrel hZ hP hPz hGZ hopen
  rw [sum_empty] at h
  omega

/-- **A sharp connected witness for a nontrivial cycle.** Let `w ∉ S` be a relative cycle on grown
edges, errors and the edges of `X`. Let every such cycle have at least `β` halves outside `X` that
are not grown, and let `x` be the number of halves of `X` that are not grown. Then there is a
connected set `T` of edges with `t` erased edges and `s` errors outside the erasure such that
`2 d + β ≤ 2 t + 4 s + 2 + x`, and `T` has at most `2 s + 1 + x / 2` further edges. -/
theorem exists_half_witness_of_cycle {S : Submodule F2 (E → F2)} {d β : ℕ} {X : Finset E}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hopen : (∀ v, ¬ O v) ∨ ∀ w, relBd ends O w = 0 →
      (∀ e, w e ≠ 0 → ∀ v, Inc ends e v → ¬ O v) → w ∈ S)
    {w : E → F2} (hw : w ∈ supp (ufErasure ends O (relBd ends O z) ε ∪ univ.filter (z · ≠ 0) ∪ X))
    (hw0 : relBd ends O w = 0) (hwS : w ∉ S)
    (hβ : ∀ w, relBd ends O w = 0 → w ∉ S →
      β ≤ ∑ e ∈ (univ.filter (w · ≠ 0) \ ufErasure ends O (relBd ends O z) ε) \ X,
        ungrownHalves ends O (relBd ends O z) ε e) :
    ∃ T : Finset E, (edgeGraph ends O).IsConnectedFinset T ∧
      2 * d + β ≤ 2 * #(T ∩ ε) + 4 * #(T.filter (z · ≠ 0) \ ε) + 2 +
        ∑ e ∈ X, ungrownHalves ends O (relBd ends O z) ε e ∧
      2 * #((T \ ε).filter (z · = 0)) ≤ 4 * #(T.filter (z · ≠ 0) \ ε) + 2 +
        ∑ e ∈ X, ungrownHalves ends O (relBd ends O z) ε e := by
  classical
  obtain ⟨F, hF, hsD, hs⟩ : ∃ F, IsForest ends O F ∧
      Spans ends O (ufErasure ends O (relBd ends O z) ε ∪ univ.filter (z · ≠ 0) ∪ X) F ∧
      ∀ t, Spans ends O (grownAt ends O (relBd ends O z) ε t)
        (F ∩ grownAt ends O (relBd ends O z) ε t) := by
    obtain ⟨F₁, hF₁, hF₁U, hs₁⟩ := exists_growthForest (ends := ends) (O := O) (relBd ends O z) ε
    obtain ⟨F, hF₁F, hF, hs⟩ := exists_spans_extending hF₁ (hF₁U.trans
      ((subset_union_left (s₂ := univ.filter (z · ≠ 0))).trans (subset_union_left (s₂ := X))))
    refine ⟨F, hF, hs, fun t => ⟨inter_subset_right, fun c hc => ?_⟩⟩
    obtain ⟨a, ha, h⟩ := (hs₁ t).2 c hc
    exact ⟨a, supp_mono (inter_subset_inter_right hF₁F) ha, h⟩
  obtain ⟨C, hC, hCz⟩ := hsD.2 z fun e he => by
    by_contra h
    exact he (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)))
  have hDU : ∀ e ∈ ufErasure ends O (relBd ends O z) ε ∪ univ.filter (z · ≠ 0) ∪ X, z e = 0 →
      e ∈ ufErasure ends O (relBd ends O z) ε ∨ e ∈ X := by
    intro e he hze
    rcases mem_union.1 he with h | h
    · rcases mem_union.1 h with h | h
      · exact Or.inl h
      · exact absurd hze (mem_filter.1 h).2
    · exact Or.inr h
  obtain ⟨e₀, he₀D, he₀F, p, hp, hrel, hne⟩ := exists_cycle_of_notMem hF hsD hw hw0 hwS
  have hcyc := relBd_cycle hrel
  have hcycE : univ.filter ((Pi.single e₀ (1 : F2) + p : E → F2) · ≠ 0) = cycleEdges p e₀ := by
    ext e
    rw [mem_filter, mem_cycleEdges_iff hp he₀F]
    simp
  have hdG : d ≤ #(cycleEdges p e₀) := by
    by_contra h
    exact hne (hd _ hcyc (hcycE ▸ not_le.1 h))
  have hG : (∀ v, ¬ O v) ∨ ∃ g ∈ cycleEdges p e₀, ∃ v, O v ∧ Inc ends g v := by
    refine hopen.imp id fun h => ?_
    by_contra hno
    push Not at hno
    exact hne (h _ hcyc fun e he v hev hv =>
      hno e ((mem_cycleEdges_iff hp he₀F).2 he) v hv hev)
  obtain ⟨T, hconn, he₀T, hTP, hT⟩ := exists_component (ends := ends) (O := O)
    (P := fun e => Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e ∨ z e ≠ 0 ∨ e = e₀)
    (e₀ := e₀) (Or.inr (Or.inr rfl))
  have hGT := cycleEdges_subset
    (P := fun e => Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e ∨ z e ≠ 0 ∨ e = e₀)
    hF hp hrel (fun e he => Or.inl (.base he)) (Or.inr (Or.inr rfl)) he₀T hT
  have hGW : ∀ e ∈ cycleEdges p e₀, e ∈ insert e₀ (linkedIn ends O z ε F C p T) := fun e he => by
    rcases mem_cycleEdges.1 he with rfl | h
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_linkedIn.2 ⟨hGT e he, .base h⟩)
  set B := (cycleEdges p e₀ \ ufErasure ends O (relBd ends O z) ε) \ X with hB
  have hBβ : β ≤ ∑ e ∈ B, ungrownHalves ends O (relBd ends O z) ε e := by
    have h := hβ _ hcyc hne
    rwa [hcycE] at h
  have h1 := card_insert_linked_half_le (X := X) (B := B) hF
    (fun e he hze => hDU e (hsD.1 he) hze) (fun e he hze => by
      obtain ⟨he, heX⟩ := mem_sdiff.1 he
      obtain ⟨he, heU⟩ := mem_sdiff.1 he
      have heD : e ∈ ufErasure ends O (relBd ends O z) ε ∪ univ.filter (z · ≠ 0) ∪ X := by
        rcases mem_cycleEdges.1 he with rfl | h
        · exact he₀D
        · exact hsD.1 (by_contra fun h' => h (hp e h'))
      exact (hDU e heD hze).elim heU heX)
    (fun e he h => (mem_sdiff.1 (mem_sdiff.1 he).1).2 (by
      rw [← grownAt_card]
      exact grownAt_mono (Nat.zero_le _) (by rwa [grownAt_zero])))
    (fun e he => hGW e (mem_sdiff.1 (mem_sdiff.1 he).1).1)
    hs hC hCz hp he₀F hrel hT (fun _ h => Or.inl h) (fun _ h => Or.inr (Or.inl h)) hGT hG
  set W' := insert e₀ (linkedIn ends O z ε F C p T)
  have h2 : (T \ ε).filter (z · = 0) ⊆ W' \ ε := fun e he => by
    obtain ⟨he, hze⟩ := mem_filter.1 he
    obtain ⟨heT, heε⟩ := mem_sdiff.1 he
    refine mem_sdiff.2 ⟨?_, heε⟩
    rcases hTP e heT with h | h | rfl
    · exact mem_insert_of_mem (mem_linkedIn.2 ⟨heT, h⟩)
    · exact absurd hze h
    · exact mem_insert_self _ _
  have h3 : cycleEdges p e₀ \ ε ⊆ W' \ ε := sdiff_subset_sdiff hGW Subset.rfl
  have h4 := card_le_card h2
  have h5 := card_le_card h3
  have h6 := card_inter_add_card_sdiff (cycleEdges p e₀) ε
  have h7 := card_le_card (inter_subset_inter_right (u := ε) hGT)
  exact ⟨T, hconn, by omega, by omega⟩

/-- **A sharp connected witness for a nontrivial cycle, in whole edges.** Let `w ∉ S` be a
relative cycle on grown edges, errors and the edges of `X`. Let every such cycle have at least `β`
edges that are neither grown nor in `X`. Then there is a connected set `T` of edges with `t` erased
edges and `s` errors outside the erasure such that `2 d + β ≤ 2 t + 4 s + 2 + 2 |X|`, and `T` has at
most `2 s + 1 + |X|` further edges. -/
theorem exists_sharp_witness_of_cycle {S : Submodule F2 (E → F2)} {d β : ℕ} {X : Finset E}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hopen : (∀ v, ¬ O v) ∨ ∀ w, relBd ends O w = 0 →
      (∀ e, w e ≠ 0 → ∀ v, Inc ends e v → ¬ O v) → w ∈ S)
    {w : E → F2} (hw : w ∈ supp (ufErasure ends O (relBd ends O z) ε ∪ univ.filter (z · ≠ 0) ∪ X))
    (hw0 : relBd ends O w = 0) (hwS : w ∉ S)
    (hβ : ∀ w, relBd ends O w = 0 → w ∉ S →
      β ≤ #((univ.filter (w · ≠ 0) \ ufErasure ends O (relBd ends O z) ε) \ X)) :
    ∃ T : Finset E, (edgeGraph ends O).IsConnectedFinset T ∧
      2 * d + β ≤ 2 * #(T ∩ ε) + 4 * #(T.filter (z · ≠ 0) \ ε) + 2 + 2 * #X ∧
      #((T \ ε).filter (z · = 0)) ≤ 2 * #(T.filter (z · ≠ 0) \ ε) + 1 + #X := by
  obtain ⟨T, hconn, h1, h2⟩ := exists_half_witness_of_cycle (β := β) (X := X) hd hopen hw hw0 hwS
    fun w' h0 hS => (hβ w' h0 hS).trans (by
      rw [card_eq_sum_ones]
      exact sum_le_sum fun e he => Nat.one_le_iff_ne_zero.2 fun h =>
        (mem_sdiff.1 (mem_sdiff.1 he).1).2 (ungrownHalves_eq_zero_iff.1 h))
  have h3 : ∑ e ∈ X, ungrownHalves ends O (relBd ends O z) ε e ≤ #X * 2 :=
    sum_le_card_nsmul _ _ 2 fun e _ => ungrownHalves_le_two _ e
  exact ⟨T, hconn, by omega, by omega⟩

/-- **A sharp connected witness for failure.** Let every relative cycle of weight less than `d` lie
in the stabilizer space `S`, and let there be no open vertices, or let every cycle that avoids the
open vertices lie in `S`. If the union-find decoder fails on the error `z` and the erasure `ε`,
there is a connected set `T` of edges with `t` erased edges and `s` errors outside the erasure such
that `d ≤ t + 2 s + 1` and `T` has at most `2 s + 1` further edges. -/
theorem exists_sharp_witness_of_fail {S : Submodule F2 (E → F2)} {d : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hopen : (∀ v, ¬ O v) ∨ ∀ w, relBd ends O w = 0 →
      (∀ e, w e ≠ 0 → ∀ v, Inc ends e v → ¬ O v) → w ∈ S)
    {F₀ : Finset E} (hF₀ : IsForest ends O F₀)
    (hs₀ : Spans ends O (ufErasure ends O (relBd ends O z) ε) F₀) {σ' : V → F2} {C₀ : E → F2}
    (hrun : Run ends O (F₀, relBd ends O z, 0) (∅, σ', C₀)) (hfail : z + C₀ ∉ S) :
    ∃ T : Finset E, (edgeGraph ends O).IsConnectedFinset T ∧
      d ≤ #(T ∩ ε) + 2 * #(T.filter (z · ≠ 0) \ ε) + 1 ∧
      #((T \ ε).filter (z · = 0)) ≤ 2 * #(T.filter (z · ≠ 0) \ ε) + 1 := by
  classical
  obtain ⟨w, hw, hw0, hwS⟩ : ∃ w ∈ supp (ufErasure ends O (relBd ends O z) ε ∪
      univ.filter (z · ≠ 0)), relBd ends O w = 0 ∧ w ∉ S := by
    by_contra hno
    push Not at hno
    exact hfail (uf_corrects_of hF₀ hs₀ hno hrun)
  obtain ⟨T, hconn, h1, h2⟩ := exists_sharp_witness_of_cycle (β := 0) (X := ∅) hd hopen
    (by rwa [union_empty]) hw0 hwS fun _ _ _ => Nat.zero_le _
  simp only [card_empty] at h1 h2
  exact ⟨T, hconn, by omega, by omega⟩

end Total

end UnionFind
