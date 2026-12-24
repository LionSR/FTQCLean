/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFindWitness

/-!
# The union-find decoder corrects `t` erasures and `s` errors when `t + 2s < d`

Theorem 1 of Delfosse–Nickerson, *Almost-linear time decoding algorithm for topological codes*,
arXiv:1709.06218v3: the union-find decoder corrects every combination of `t` erased qubits and
`s` errors with `t + 2s < d`. The printed proof bounds the diameter of the grown clusters and
concludes that they support no nontrivial logical operator; this step does not hold
(`docs/paper-gaps/dn_cluster_diameter.tex`). Here is a proof of the theorem by a different
argument, on every finite graph with open vertices (`uf_corrects`).

Take a relative forest `F` that spans the grown edges after every round and also the grown edges
together with the error (`exists_growthForest_errors`). If the decoder fails, some fundamental
cycle `G` of `F` is not a stabilizer (`exists_cycle_of_notMem`), so `d ≤ |G|`. After every round
`G` leaves each cluster without open vertices by at most two edges (`card_crosses_le_two`), so
its activity in a round is at most twice the number of active clusters it meets, and each of these
is left by an edge of the error. As an edge collects activity at most `2` over all rounds, and
exactly `2` if it joins two clusters when it is completed, the cycle has outside the erasure at
most twice as many edges as the error (`card_cycle_le`). Hence `d ≤ |G| ≤ t + 2s`.

The bound `card_cycle_le` is local: only the errors connected with the cycle count. This is what
gives a threshold with the same exponent, see `FTQCLean/FT/Counting/UnionFindTail.lean`.
-/

open Finset Peeling

namespace UnionFind

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

/-! ### Fundamental cycles -/

section Cycle

variable {F X : Finset E} {p : E → F2} {e₀ : E}

/-- The edges of the fundamental cycle of `e₀`, where `p` is the vector supported in the forest
with the same boundary as `e₀`. -/
def cycleEdges (p : E → F2) (e₀ : E) : Finset E := insert e₀ (univ.filter (p · ≠ 0))

omit [Fintype V] [DecidableEq V] [DecidablePred O] in
theorem mem_cycleEdges {e : E} : e ∈ cycleEdges p e₀ ↔ e = e₀ ∨ p e ≠ 0 := by
  simp [cycleEdges]

theorem mem_cycleEdges_iff (hp : p ∈ supp F) (he₀ : e₀ ∉ F) {e : E} :
    e ∈ cycleEdges p e₀ ↔ (Pi.single e₀ (1 : F2) + p : E → F2) e ≠ 0 := by
  rw [mem_cycleEdges]
  by_cases h : e = e₀
  · subst h; simp [hp e he₀]
  · simp [h]

/-- If the ends of `e₀` lie in one cluster, its path in the forest consists of edges of `X`. -/
theorem mem_of_loop (hF : IsForest ends O F) (hs : Spans ends O X (F ∩ X)) (hp : p ∈ supp F)
    (hrel : relBd ends O p = relBd ends O (Pi.single e₀ 1))
    (hloop : (ends e₀).2 ∈ cluster ends X (ends e₀).1) {e : E} (he : p e ≠ 0) : e ∈ X := by
  obtain ⟨q₀, hq₀, hbd⟩ := bd_of_reachable (mem_cluster.1 hloop)
  obtain ⟨a, ha, hrela⟩ := hs.2 q₀ hq₀
  have h1 : relBd ends O a = relBd ends O p := by
    rw [hrela, hrel]
    funext w
    rw [relBd_eq_ite (O := O) q₀, relBd_eq_ite (O := O) (Pi.single e₀ 1), hbd, bd_single]
  have h2 := hF.eq_of_relBd_eq (supp_mono inter_subset_left ha) hp h1
  by_contra h
  exact he (h2 ▸ ha e fun h' => h (mem_inter.1 h').2)

open Classical in
/-- **A fundamental cycle leaves a cluster by at most two edges.** Here `F` is a relative forest
such that `F ∩ X` spans `X`, the cluster has no open vertices, and the cycle is that of an edge
`e₀` outside `F`. -/
theorem card_crosses_le_two (hF : IsForest ends O F) (hs : Spans ends O X (F ∩ X))
    (hp : p ∈ supp F) (he₀ : e₀ ∉ F) (hrel : relBd ends O p = relBd ends O (Pi.single e₀ 1))
    {S : Finset V} (hS : S ∈ clusters ends X) (hN : ∀ v ∈ S, ¬ O v) :
    #((cycleEdges p e₀).filter (Crosses ends S)) ≤ 2 := by
  by_cases hloop : (ends e₀).2 ∈ cluster ends X (ends e₀).1
  · -- the cycle lies in one cluster
    rw [filter_eq_empty_iff.2, card_empty]
    · exact Nat.zero_le _
    · intro e he hcr
      obtain ⟨v, rfl⟩ := mem_clusters.1 hS
      rcases mem_cycleEdges.1 he with rfl | he
      · exact notMem_cluster_of_crosses hcr hloop
      · exact not_crosses_of_mem (mem_of_loop hF hs hp hrel hloop he) v hcr
  set Y := (cycleEdges p e₀).filter fun e => (ends e).2 ∉ cluster ends X (ends e).1 with hYdef
  have hfil : ∀ S ∈ clusters ends X,
      (cycleEdges p e₀).filter (Crosses ends S) = Y.filter (Crosses ends S) := by
    intro S hS
    obtain ⟨v, rfl⟩ := mem_clusters.1 hS
    ext e
    simp only [hYdef, mem_filter]
    exact ⟨fun h => ⟨⟨h.1, notMem_cluster_of_crosses h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have hYne : ∀ e ∈ Y, (ends e).2 ∉ cluster ends X (ends e).1 := fun e he => (mem_filter.1 he).2
  set T := touched ends O X Y with hT
  -- every touched cluster is left by an even number of edges
  have heven : ∀ S ∈ T, Even #(Y.filter (Crosses ends S)) := by
    intro S hS
    obtain ⟨⟨v, rfl⟩, hN, -⟩ := mem_touched.1 hS
    have h1 : ∑ w ∈ cluster ends X v, relBd ends O (Pi.single e₀ (1 : F2) + p) w = 0 := by
      rw [map_add, hrel, F2.vec_add_self]; simp
    rw [sum_relBd_eq hN] at h1
    have h2 : ∑ e with Crosses ends (cluster ends X v) e, (Pi.single e₀ (1 : F2) + p : E → F2) e =
        ((#(Y.filter (Crosses ends (cluster ends X v))) : ℕ) : F2) := by
      rw [← hfil _ (cluster_mem_clusters _ v), card_eq_sum_ones, Nat.cast_sum]
      symm
      refine sum_subset_zero_on_sdiff (fun e he => ?_) (fun e he => ?_) (fun e he => ?_)
      · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2⟩
      · obtain ⟨h3, h4⟩ := mem_sdiff.1 he
        by_contra h
        exact h4 (mem_filter.2 ⟨(mem_cycleEdges_iff hp he₀).2 h, (mem_filter.1 h3).2⟩)
      · have h3 := F2.eq_one_of_ne_zero ((mem_cycleEdges_iff hp he₀).1 (mem_filter.1 he).1)
        rw [h3, Nat.cast_one]
    rw [h2] at h1
    exact (ZMod.natCast_eq_zero_iff_even).1 h1
  have htwo : ∀ S ∈ T, 2 ≤ #(Y.filter (Crosses ends S)) := by
    intro S hS
    obtain ⟨e, he, hcr⟩ := (mem_touched.1 hS).2.2
    have h1 : 0 < #(Y.filter (Crosses ends S)) := card_pos.2 ⟨e, mem_filter.2 ⟨he, hcr⟩⟩
    obtain ⟨k, hk⟩ := heven S hS
    omega
  -- the number of clusters with open vertices at the ends of an edge
  let o : E → ℕ := fun e =>
    #(({cluster ends X (ends e).1, cluster ends X (ends e).2} : Finset (Finset V)).filter
      fun S => ∃ v ∈ S, O v)
  have hcross : ∀ e v, Crosses ends (cluster ends X v) e →
      cluster ends X v ∈ ({cluster ends X (ends e).1, cluster ends X (ends e).2} :
        Finset (Finset V)) := fun e v h => by simpa using eq_of_crosses h
  have hcr1 : ∀ e ∈ Y, Crosses ends (cluster ends X (ends e).1) e := fun e he h =>
    hYne e he (h.1 (self_mem_cluster _ _))
  have hcr2 : ∀ e ∈ Y, Crosses ends (cluster ends X (ends e).2) e := fun e he h =>
    hYne e he (by
      have h1 := h.2 (self_mem_cluster _ _)
      rw [cluster_eq_of_mem h1]; exact self_mem_cluster _ _)
  have hdeg : ∀ e ∈ Y, #(T.filter fun S => Crosses ends S e) + o e = 2 := by
    intro e he
    have h1 : T.filter (fun S => Crosses ends S e) =
        ({cluster ends X (ends e).1, cluster ends X (ends e).2} : Finset (Finset V)).filter
          fun S => ¬ ∃ v ∈ S, O v := by
      ext S
      simp only [mem_filter, hT, mem_touched]
      constructor
      · rintro ⟨⟨⟨v, rfl⟩, h2, -⟩, h3⟩
        exact ⟨hcross e v h3, fun ⟨w, hw, hO⟩ => h2 w hw hO⟩
      · rintro ⟨h2, h3⟩
        push Not at h3
        simp only [mem_insert, mem_singleton] at h2
        rcases h2 with rfl | rfl
        · exact ⟨⟨⟨_, rfl⟩, h3, e, he, hcr1 e he⟩, hcr1 e he⟩
        · exact ⟨⟨⟨_, rfl⟩, h3, e, he, hcr2 e he⟩, hcr2 e he⟩
    rw [h1, add_comm, card_filter_add_card_filter_not, card_pair]
    intro h
    exact hYne e he (h ▸ self_mem_cluster _ _)
  have hsum : ∑ S ∈ T, #(Y.filter (Crosses ends S)) + ∑ e ∈ Y, o e = 2 * #Y := by
    have h1 : ∑ S ∈ T, #(Y.filter (Crosses ends S)) =
        ∑ e ∈ Y, #(T.filter fun S => Crosses ends S e) :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    rw [h1, ← sum_add_distrib, sum_congr rfl hdeg, sum_const, smul_eq_mul, mul_comm]
  -- without `e₀` the edges form a forest
  have he₀Y : e₀ ∈ Y := mem_filter.2 ⟨mem_cycleEdges.2 (Or.inl rfl), hloop⟩
  have hY0 : Y.erase e₀ ⊆ F := fun e he => by
    obtain ⟨h1, h2⟩ := mem_erase.1 he
    by_contra h
    exact (mem_cycleEdges.1 (mem_filter.1 h2).1).elim h1 fun h' => h' (hp e h)
  have hY0ne : ∀ e ∈ Y.erase e₀, (ends e).2 ∉ cluster ends X (ends e).1 := fun e he =>
    hYne e (mem_erase.1 he).2
  have hT0 : touched ends O X (Y.erase e₀) ⊆ T := fun S hS => by
    obtain ⟨h1, h2, e, he, h3⟩ := mem_touched.1 hS
    exact mem_touched.2 ⟨h1, h2, e, (mem_erase.1 he).2, h3⟩
  have hcard : #(Y.erase e₀) + 1 = #Y := card_erase_add_one he₀Y
  have hbound : ∑ S ∈ T, #(Y.filter (Crosses ends S)) ≤ 2 * #T := by
    rcases Nat.lt_or_ge (∑ e ∈ Y, o e) 2 with ho | ho
    · have hev : Even (∑ S ∈ T, #(Y.filter (Crosses ends S))) := Finset.even_sum _ heven
      have ho0 : ∑ e ∈ Y, o e = 0 := by
        obtain ⟨k, hk⟩ := hev
        omega
      have hoe : ∀ e ∈ Y, o e = 0 := fun e he => sum_eq_zero_iff.1 ho0 e he
      -- no cluster at an end of an edge has open vertices, so one parity is redundant
      have hA : cluster ends X (ends e₀).1 ∈ T := by
        refine mem_touched.2 ⟨⟨_, rfl⟩, fun v hv hO => ?_, e₀, he₀Y, hcr1 e₀ he₀Y⟩
        have h1 := filter_eq_empty_iff.1 (card_eq_zero.1 (hoe e₀ he₀Y))
        exact h1 (mem_insert_self _ _) ⟨v, hv, hO⟩
      have h1 : #(Y.erase e₀) ≤ #(T.erase (cluster ends X (ends e₀).1)) := by
        refine card_le_card_of_determines hF hs hY0 hY0ne fun c hc hR S hS => ?_
        by_cases hSA : S = cluster ends X (ends e₀).1
        · subst hSA
          have hbd : ∀ S ∈ T, ∑ v ∈ S, bd ends c v = ∑ e with Crosses ends S e, c e := by
            intro S hS
            rw [← sum_relBd_eq (O := O) (mem_touched.1 hS).2.1]
            exact sum_congr rfl fun v hv => by
              rw [relBd_eq_ite (O := O) c, ite_eq_right ((mem_touched.1 hS).2.1 v hv)]
          have htot : ∑ S ∈ T, ∑ v ∈ S, bd ends c v = 0 := by
            rw [sum_congr rfl hbd]
            simp only [sum_filter]
            rw [sum_comm]
            refine sum_eq_zero fun e _ => ?_
            rw [← sum_filter, sum_const]
            by_cases he : e ∈ Y.erase e₀
            · have h2 := hdeg e (mem_erase.1 he).2
              rw [hoe e (mem_erase.1 he).2, add_zero] at h2
              rw [h2, two_nsmul, F2.add_self]
            · rw [hc e he, smul_zero]
          rw [← add_sum_erase _ _ hA, sum_eq_zero hR, add_zero] at htot
          exact htot
        · exact hR S (mem_erase.2 ⟨hSA, hT0 hS⟩)
      have h2 := card_erase_add_one hA
      omega
    · have h1 := (card_le_card_touched hF hs hY0 hY0ne).trans (card_le_card hT0)
      omega
  rw [hfil S hS]
  by_cases hST : S ∈ T
  · have h1 := card_erase_add_one hST
    have h2 : 2 * #(T.erase S) ≤ ∑ S' ∈ T.erase S, #(Y.filter (Crosses ends S')) := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun S' hS' => htwo S' (mem_erase.1 hS').2
    rw [← add_sum_erase _ _ hST] at hbound
    omega
  · rw [filter_eq_empty_iff.2, card_empty]
    · exact Nat.zero_le _
    · exact fun e he hcr => hST (mem_touched.2 ⟨mem_clusters.1 hS, hN, e, he, hcr⟩)

omit [Fintype V] in
/-- **Some fundamental cycle is not a stabilizer.** If `F` is a relative forest spanning `D` and
`w` a relative cycle supported in `D` that is not in `S`, then the fundamental cycle of some edge
`e₀ ∈ D` outside `F` is not in `S`. -/
theorem exists_cycle_of_notMem {S : Submodule F2 (E → F2)} {D : Finset E} {w : E → F2}
    (hF : IsForest ends O F) (hs : Spans ends O D F) (hw : w ∈ supp D)
    (hw0 : relBd ends O w = 0) (hwS : w ∉ S) :
    ∃ e₀ ∈ D, e₀ ∉ F ∧ ∃ p ∈ supp F, relBd ends O p = relBd ends O (Pi.single e₀ 1) ∧
      Pi.single e₀ (1 : F2) + p ∉ S := by
  choose! π hπF hπ using fun e (he : e ∈ D) => hs.2 (Pi.single e 1) (single_mem_supp he 1)
  have hdec : w = ∑ e ∈ D, w e • Pi.single e (1 : F2) := by
    funext e
    rw [Finset.sum_apply]
    by_cases he : e ∈ D
    · rw [sum_eq_single_of_mem e he fun b _ hb => by simp [Ne.symm hb]]
      simp
    · rw [hw e he]
      refine (sum_eq_zero fun b hb => ?_).symm
      have : e ≠ b := fun h => he (h ▸ hb)
      simp [this]
  have hzero : ∑ e ∈ D, w e • π e = 0 := by
    refine hF _ (Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (hπF e he)) ?_
    rw [map_sum]
    refine Eq.trans (sum_congr rfl fun e he => ?_) ((map_sum (relBd ends O) _ _).symm.trans
      ((congrArg _ hdec).symm.trans hw0))
    rw [map_smul, map_smul, hπ e he]
  obtain ⟨e₀, he₀, hne⟩ : ∃ e ∈ D, Pi.single e (1 : F2) + π e ∉ S := by
    by_contra h
    push Not at h
    refine hwS ?_
    have h2 : w = ∑ e ∈ D, w e • (Pi.single e (1 : F2) + π e) := by
      simp only [smul_add, sum_add_distrib]
      rw [hzero, add_zero, ← hdec]
    rw [h2]
    exact Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (h e he)
  refine ⟨e₀, he₀, fun h => hne ?_, π e₀, hπF e₀ he₀, hπ e₀ he₀, hne⟩
  rw [hF.eq_of_relBd_eq (hπF e₀ he₀) (single_mem_supp h 1) (hπ e₀ he₀), F2.vec_add_self]
  exact Submodule.zero_mem _

end Cycle

/-! ### The cycle inequality -/

section Inequality

variable {z : E → F2} {ε F : Finset E} {C p : E → F2} {P : E → Prop} {Z : Finset E} {e₀ : E}

omit [DecidableEq V] [DecidablePred O] in
/-- If a completed edge outside the erasure has collected activity less than `2`, one of its halves
was grown in a round in which both ends lay in one active cluster. -/
theorem exists_round_of_activity_lt {σ : V → F2} {T : ℕ} {e : E}
    (he : e ∈ grownAt ends O σ ε T) (heε : e ∉ ε)
    (h : ∑ t ∈ range T, activity ends O σ ε t e < 2) :
    ∃ t < T, (ends e).2 ∈ cluster ends (grownAt ends O σ ε t) (ends e).1 ∧
      IsActive O σ (cluster ends (grownAt ends O σ ε t) (ends e).1) := by
  classical
  by_contra hno
  push Not at hno
  have key : ∀ t ≤ T, halfCount ends O σ ε t e ≤ ∑ s ∈ range t, activity ends O σ ε s e := by
    intro t
    induction t with
    | zero => simp [halfCount_zero_of_notMem heε]
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      rw [sum_range_succ]
      by_cases hcl : (ends e).2 ∈ cluster ends (grownAt ends O σ ε t) (ends e).1
      · rw [halfCount_succ_of_not_isActive hcl (hno t (by omega) hcl)]
        omega
      · rw [halfCount_succ hcl]
        omega
  have h1 := key T le_rfl
  rw [halfCount_eq_two_iff.2 he] at h1
  omega

/-- **The cycle inequality.** Let `F` be a relative forest that spans the grown edges after every
round and consists of grown edges and edges of the error, `C` the correction supported in `F`, and
`G` the fundamental cycle of an edge `e₀` outside `F`. Let `Z` be a union of components of the
linked edges, the error and `e₀` that contains `G`. Then outside the erasure `G` has at most twice
as many edges as the error has in `Z`. If `e₀` was completed inside one active cluster, an error of
`Z` has to leave this cluster (`hextra`). -/
theorem card_cycle_le (hF : IsForest ends O F)
    (hFU : ∀ e ∈ F, z e = 0 → e ∈ ufErasure ends O (relBd ends O z) ε)
    (hs : ∀ t, Spans ends O (grownAt ends O (relBd ends O z) ε t)
      (F ∩ grownAt ends O (relBd ends O z) ε t))
    (hCz : relBd ends O C = relBd ends O z) (hp : p ∈ supp F) (he₀ : e₀ ∉ F)
    (hrel : relBd ends O p = relBd ends O (Pi.single e₀ 1))
    (hZ : IsUnionOfComponents ends O P Z)
    (hP : ∀ e, Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e → P e)
    (hPz : ∀ e, z e ≠ 0 → P e) (hGZ : ∀ e ∈ cycleEdges p e₀, e ∈ Z)
    (hextra : e₀ ∈ ε ∨ z e₀ ≠ 0 ∨
      2 ≤ ∑ t ∈ range (Fintype.card (E × Bool)), activity ends O (relBd ends O z) ε t e₀ ∨
      ∃ t < Fintype.card (E × Bool),
        (ends e₀).2 ∈ cluster ends (grownAt ends O (relBd ends O z) ε t) (ends e₀).1 ∧
        ∃ v, IsActive O (relBd ends O z) (cluster ends (grownAt ends O (relBd ends O z) ε t) v) ∧
          ∃ e ∈ Z, z e ≠ 0 ∧
            Crosses ends (cluster ends (grownAt ends O (relBd ends O z) ε t) v) e) :
    #(cycleEdges p e₀ \ ε) ≤ 2 * #(Z.filter (z · ≠ 0) \ ε) := by
  classical
  rw [← grownAt_card] at hFU
  generalize Fintype.card (E × Bool) = T at hFU hextra
  set σ := relBd ends O z with hσ
  set G := cycleEdges p e₀ with hG
  set A : E → ℕ := fun e => ∑ t ∈ range T, activity ends O σ ε t e with hA
  have hA2 : ∀ e, A e ≤ 2 := fun e => (sum_activity_le T e).trans (halfCount_le_two T e)
  -- one round
  have herr : ∀ t v, IsActive O σ (cluster ends (grownAt ends O σ ε t) v) →
      (∃ e ∈ Z, z e ≠ 0 ∧ Crosses ends (cluster ends (grownAt ends O σ ε t) v) e) →
      cluster ends (grownAt ends O σ ε t) v ∈
        activeTouched ends O σ ε (Z.filter (z · ≠ 0)) t := by
    rintro t v h1 ⟨e, h2, h3, h4⟩
    exact mem_filter.2 ⟨cluster_mem_clusters _ v, h1, e, mem_filter.2 ⟨h2, h3⟩, h4⟩
  have hcount : ∀ t, #(activeTouched ends O σ ε (Z.filter (z · ≠ 0)) t) ≤
      ∑ e ∈ Z.filter (z · ≠ 0), activity ends O σ ε t e := by
    intro t
    rw [sum_activity_eq, card_eq_sum_ones]
    refine sum_le_sum fun S hS => ?_
    obtain ⟨-, -, e, he, hcr⟩ := mem_filter.1 hS
    exact card_pos.2 ⟨e, mem_filter.2 ⟨he, hcr⟩⟩
  have hround : ∀ t, ∑ e ∈ G, activity ends O σ ε t e ≤
      2 * ∑ e ∈ Z.filter (z · ≠ 0), activity ends O σ ε t e := by
    intro t
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (hcount t))
    rw [sum_activity_eq]
    refine le_trans (sum_le_card_nsmul _ _ 2 fun S hS => ?_) ?_
    · obtain ⟨h1, h2, -⟩ := mem_filter.1 hS
      convert card_crosses_le_two hF (hs t) hp he₀ hrel h1 h2.1
    · rw [smul_eq_mul, mul_comm]
      refine Nat.mul_le_mul_left 2 (card_le_card fun S hS => ?_)
      obtain ⟨hS, hact, f, hf, hfS⟩ := mem_filter.1 hS
      obtain ⟨v, rfl⟩ := mem_clusters.1 hS
      -- an edge of the path leaves the cluster
      obtain ⟨g, hg, hgS⟩ : ∃ g, p g ≠ 0 ∧
          Crosses ends (cluster ends (grownAt ends O σ ε t) v) g := by
        rcases mem_cycleEdges.1 hf with rfl | hf
        · by_contra hno
          push Not at hno
          have h1 : ∑ w ∈ cluster ends (grownAt ends O σ ε t) v, relBd ends O p w = 0 := by
            rw [sum_relBd_eq hact.1]
            refine sum_eq_zero fun e he => ?_
            by_contra h
            exact hno e h (mem_filter.1 he).2
          rw [hrel, sum_relBd_eq hact.1, sum_eq_single_of_mem f (mem_filter.2 ⟨mem_univ _, hfS⟩)
            fun b _ hb => by simp [hb]] at h1
          simp at h1
        · exact ⟨f, hf, hfS⟩
      exact herr t v hact (exists_error_of_active hs hZ hP hPz hCz hact (.base hg) hgS
        (hGZ g (mem_cycleEdges.2 (Or.inr hg))))
  -- all rounds, with a gain of `2` if `e₀` collected less than `2`
  have htotal : ∑ e ∈ G, A e + (if e₀ ∈ ε ∨ z e₀ ≠ 0 ∨ 2 ≤ A e₀ then 0 else 2) ≤
      2 * ∑ e ∈ Z.filter (z · ≠ 0), A e := by
    have h1 : ∑ e ∈ G, A e = ∑ t ∈ range T, ∑ e ∈ G, activity ends O σ ε t e := sum_comm
    have h2 : ∑ e ∈ Z.filter (z · ≠ 0), A e =
        ∑ t ∈ range T, ∑ e ∈ Z.filter (z · ≠ 0), activity ends O σ ε t e := sum_comm
    rw [h1, h2, mul_sum]
    split_ifs with hc
    · rw [add_zero]
      exact sum_le_sum fun t _ => hround t
    · obtain ⟨t, htT, hloop, v, hact, herrv⟩ : ∃ t < T,
          (ends e₀).2 ∈ cluster ends (grownAt ends O σ ε t) (ends e₀).1 ∧
          ∃ v, IsActive O σ (cluster ends (grownAt ends O σ ε t) v) ∧
            ∃ e ∈ Z, z e ≠ 0 ∧ Crosses ends (cluster ends (grownAt ends O σ ε t) v) e := by
        tauto
      rw [← add_sum_erase _ _ (mem_range.2 htT),
        ← add_sum_erase (range T) (fun t => 2 * _) (mem_range.2 htT)]
      have h3 : ∑ e ∈ G, activity ends O σ ε t e = 0 := by
        refine sum_eq_zero fun e he => ?_
        rcases mem_cycleEdges.1 he with rfl | he
        · exact activity_eq_zero_of_mem_cluster hloop
        · exact activity_eq_zero_of_mem (mem_of_loop hF (hs t) hp hrel hloop he)
      have h4 := (card_pos.2 ⟨_, herr t v hact herrv⟩).trans_le (hcount t)
      have h5 := sum_le_sum fun s (_ : s ∈ (range T).erase t) => hround s
      omega
  -- the edges of the cycle outside the error
  have hG1 : 2 * #((G \ ε).filter (z · = 0)) ≤ ∑ e ∈ (G \ ε).filter (z · = 0), A e +
      (if e₀ ∈ ε ∨ z e₀ ≠ 0 ∨ 2 ≤ A e₀ then 0 else 2) := by
    have h1 : ∀ e ∈ (G \ ε).filter (z · = 0), e ≠ e₀ → 2 ≤ A e := by
      intro e he hne
      obtain ⟨he, hze⟩ := mem_filter.1 he
      obtain ⟨heG, heε⟩ := mem_sdiff.1 he
      have heF : e ∈ F := by
        by_contra h
        exact (mem_cycleEdges.1 heG).elim hne fun h' => h' (hp e h)
      exact two_le_sum_activity (σ := σ) (ε := ε) hF hs heF heε (hFU e heF hze)
    by_cases h0 : e₀ ∈ (G \ ε).filter (z · = 0)
    · have h2 := card_erase_add_one h0
      have h3 : 2 * #(((G \ ε).filter (z · = 0)).erase e₀) ≤
          ∑ e ∈ ((G \ ε).filter (z · = 0)).erase e₀, A e := by
        rw [mul_comm, ← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun e he => h1 e (mem_erase.1 he).2 (mem_erase.1 he).1
      rw [← add_sum_erase _ _ h0]
      obtain ⟨h4, h5⟩ := mem_filter.1 h0
      have h6 := (mem_sdiff.1 h4).2
      split_ifs with hc
      · have : 2 ≤ A e₀ := by tauto
        omega
      · omega
    · rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact (sum_le_sum fun e he => h1 e he fun h => h0 (h ▸ he)).trans (Nat.le_add_right _ _)
  -- bookkeeping
  set M := Z.filter (z · ≠ 0) \ ε with hM
  have hG2M : (G \ ε).filter (z · ≠ 0) ⊆ M := fun e he => by
    obtain ⟨he, hze⟩ := mem_filter.1 he
    obtain ⟨heG, heε⟩ := mem_sdiff.1 he
    exact mem_sdiff.2 ⟨mem_filter.2 ⟨hGZ e heG, hze⟩, heε⟩
  have h1 : ∑ e ∈ Z.filter (z · ≠ 0), A e = ∑ e ∈ M, A e := by
    refine (sum_subset sdiff_subset fun e he he' => sum_activity_eq_zero T ?_).symm
    by_contra h
    exact he' (mem_sdiff.2 ⟨he, h⟩)
  have h2 : ∑ e ∈ (G \ ε).filter (z · = 0), A e + ∑ e ∈ (G \ ε).filter (z · ≠ 0), A e ≤
      ∑ e ∈ G, A e := by
    rw [sum_filter_add_sum_filter_not]
    exact sum_le_sum_of_subset sdiff_subset
  have h3 : ∑ e ∈ M \ (G \ ε).filter (z · ≠ 0), A e + ∑ e ∈ (G \ ε).filter (z · ≠ 0), A e =
      ∑ e ∈ M, A e := sum_sdiff hG2M
  have h4 : ∑ e ∈ M \ (G \ ε).filter (z · ≠ 0), A e ≤ #(M \ (G \ ε).filter (z · ≠ 0)) * 2 :=
    sum_le_card_nsmul _ _ 2 fun e _ => hA2 e
  have h5 : ∑ e ∈ (G \ ε).filter (z · ≠ 0), A e ≤ #((G \ ε).filter (z · ≠ 0)) * 2 :=
    sum_le_card_nsmul _ _ 2 fun e _ => hA2 e
  have h6 : #((G \ ε).filter (z · = 0)) + #((G \ ε).filter (z · ≠ 0)) = #(G \ ε) :=
    card_filter_add_card_filter_not _
  have h7 := card_sdiff_add_card_eq_card hG2M
  omega

end Inequality

/-! ### Delfosse–Nickerson, Theorem 1 -/

section Correct

variable {z : E → F2} {ε : Finset E}

variable (ends O z ε) in
/-- A relative forest `F` that spans the grown edges after every round and the grown edges together
with the error. -/
theorem exists_growthForest_errors :
    ∃ F, IsForest ends O F ∧
      Spans ends O (ufErasure ends O (relBd ends O z) ε ∪ univ.filter (z · ≠ 0)) F ∧
      ∀ t, Spans ends O (grownAt ends O (relBd ends O z) ε t)
        (F ∩ grownAt ends O (relBd ends O z) ε t) := by
  obtain ⟨F₁, hF₁, hF₁U, hs₁⟩ := exists_growthForest (ends := ends) (O := O) (relBd ends O z) ε
  obtain ⟨F, hF₁F, hF, hs⟩ := exists_spans_extending hF₁
    (hF₁U.trans (subset_union_left (s₂ := univ.filter (z · ≠ 0))))
  refine ⟨F, hF, hs, fun t => ⟨inter_subset_right, fun c hc => ?_⟩⟩
  obtain ⟨a, ha, h⟩ := (hs₁ t).2 c hc
  exact ⟨a, supp_mono (inter_subset_inter_right hF₁F) ha, h⟩

/-- **A failure gives a long cycle.** If the union-find decoder fails and every relative cycle of
weight less than `d` lies in the stabilizer space `S`, some fundamental cycle of the growth forest
has at least `d` edges. -/
theorem exists_cycle_of_fail {F₀ : Finset E} {S : Submodule F2 (E → F2)} {d : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hF₀ : IsForest ends O F₀) (hs₀ : Spans ends O (ufErasure ends O (relBd ends O z) ε) F₀)
    {σ' : V → F2} {C₀ : E → F2} (hrun : Run ends O (F₀, relBd ends O z, 0) (∅, σ', C₀))
    (hfail : z + C₀ ∉ S) :
    ∃ F, IsForest ends O F ∧
      (∀ e ∈ F, z e = 0 → e ∈ ufErasure ends O (relBd ends O z) ε) ∧
      (∀ t, Spans ends O (grownAt ends O (relBd ends O z) ε t)
        (F ∩ grownAt ends O (relBd ends O z) ε t)) ∧
      (∃ C ∈ supp F, relBd ends O C = relBd ends O z) ∧
      ∃ e₀ ∉ F, (z e₀ = 0 → e₀ ∈ ufErasure ends O (relBd ends O z) ε) ∧
        ∃ p ∈ supp F, relBd ends O p = relBd ends O (Pi.single e₀ 1) ∧ d ≤ #(cycleEdges p e₀) := by
  obtain ⟨F, hF, hsD, hs⟩ := exists_growthForest_errors ends O z ε
  obtain ⟨C, hC, hCz⟩ := hsD.2 z fun e he => by
    by_contra h
    exact he (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩))
  have hD : ∀ e ∈ ufErasure ends O (relBd ends O z) ε ∪ univ.filter (z · ≠ 0), z e = 0 →
      e ∈ ufErasure ends O (relBd ends O z) ε := fun e he hze =>
    (mem_union.1 he).resolve_right fun h => (mem_filter.1 h).2 hze
  obtain ⟨w, hw, hw0, hwS⟩ : ∃ w ∈ supp (ufErasure ends O (relBd ends O z) ε ∪
      univ.filter (z · ≠ 0)), relBd ends O w = 0 ∧ w ∉ S := by
    by_contra hno
    push Not at hno
    exact hfail (uf_corrects_of hF₀ hs₀ hno hrun)
  obtain ⟨e₀, he₀D, he₀F, p, hp, hrel, hne⟩ := exists_cycle_of_notMem hF hsD hw hw0 hwS
  refine ⟨F, hF, fun e he => hD e (hsD.1 he), hs, ⟨C, hC, hCz⟩, e₀, he₀F, hD e₀ he₀D, p, hp, hrel,
    ?_⟩
  by_contra h
  refine hne (hd _ (by rw [map_add, hrel, F2.vec_add_self]) (lt_of_le_of_lt ?_ (not_le.1 h)))
  exact card_le_card fun e he => (mem_cycleEdges_iff hp he₀F).2 (mem_filter.1 he).2

/-- **Delfosse–Nickerson, Theorem 1.** Let every relative cycle of weight less than `d` lie in the
stabilizer space `S`. If `t` edges are erased and the error `z` has `s` edges outside the erasure
with `t + 2s < d`, the union-find decoder corrects the error: for every spanning relative forest
of the grown erasure and every complete run of the peeling loop, the residual error `z + C` lies
in `S`.

Source: arXiv:1709.06218v3, Theorem 1, there for the toric code; here for every finite graph with
open vertices, where clusters with an open vertex do not grow. The printed proof has a gap
(`docs/paper-gaps/dn_cluster_diameter.tex`); this proof does not use the diameter of clusters. -/
theorem uf_corrects {F₀ : Finset E} {S : Submodule F2 (E → F2)} {d : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hts : #ε + 2 * #(univ.filter (z · ≠ 0) \ ε) < d) (hF₀ : IsForest ends O F₀)
    (hs₀ : Spans ends O (ufErasure ends O (relBd ends O z) ε) F₀) {σ' : V → F2} {C₀ : E → F2}
    (hrun : Run ends O (F₀, relBd ends O z, 0) (∅, σ', C₀)) : z + C₀ ∈ S := by
  classical
  by_contra hfail
  obtain ⟨F, hF, hFU, hs, ⟨C, -, hCz⟩, e₀, he₀F, he₀U, p, hp, hrel, hdG⟩ :=
    exists_cycle_of_fail hd hF₀ hs₀ hrun hfail
  have h1 := card_cycle_le (P := fun _ => True) (Z := univ) hF hFU hs hCz hp he₀F hrel
    (fun _ _ _ _ _ _ _ _ _ => mem_univ _) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ => mem_univ _) (by
      by_contra hno
      push Not at hno
      obtain ⟨h1, h2, h3, h4⟩ := hno
      have he₀U := he₀U h2
      rw [← grownAt_card] at he₀U
      obtain ⟨t, ht, hcl, hact⟩ := exists_round_of_activity_lt he₀U h1 h3
      have h5 := hact.2
      rw [sum_relBd_eq hact.1] at h5
      obtain ⟨e, he, hze⟩ := exists_ne_zero_of_sum_ne_zero (h5.trans_ne one_ne_zero)
      exact h4 t ht hcl _ hact e (mem_univ _) hze (mem_filter.1 he).2)
  have h2 := card_le_card (inter_subset_right (s₁ := cycleEdges p e₀) (s₂ := ε))
  have h3 := card_inter_add_card_sdiff (cycleEdges p e₀) ε
  omega

end Correct

end UnionFind
