/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.UnionFind.Locality

/-!
# What a local decoder leaves behind

A detector graph without open vertices, and a decoder that finds the correction of an edge from the
syndrome within distance `6R` by `3R` rounds of union-find growth (`localCorr`). For small `R` it
fails somewhere in a large system. This file shows that its failures are confined.

A vertex `v` is *bad* for the faults `Φ` (`BadAt`) if there is a connected set of more than `R`
edges, one tenth of which are faults within distance `7R + 1` of `v`. So badness is decided by the
faults near `v`.

* `localCorr_eq_ufCorr`: without a dense connected set the decoder agrees with the union-find
  decoder on the whole graph.
* `close_of_not_bad`: let `w` be the residual error. A component of `w` that contains a vertex which
  is not bad stays within distance `R` of this vertex and has no syndrome.
* `exists_residual`: so `w` is the sum of cycles of radius `R` and of a vector supported on edges
  between bad vertices.

This is the step from one level of a hierarchical decoder to the next: the bad vertices are the
faults of the next level.
-/

open Finset Peeling

namespace UnionFind

open ClusterAutomaton Automaton

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O] {num : V → ℕ}

/-- There is a path of at most `n` edges from `x` to `y`. -/
def Close (ends : E → V × V) (n : ℕ) (x y : V) : Prop :=
  ∃ w : (LabelledCycles.graph ends (univ : Finset E)).Walk x y, w.length ≤ n

section Close

omit [Fintype V] [DecidableEq V] [DecidableEq E]

theorem Close.refl (n : ℕ) (x : V) : Close ends n x x := ⟨.nil, Nat.zero_le _⟩

theorem Close.symm {n : ℕ} {x y : V} (h : Close ends n x y) : Close ends n y x := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.reverse, by rwa [SimpleGraph.Walk.length_reverse]⟩

theorem Close.trans {m n : ℕ} {x y v : V} (h : Close ends m x y) (h' : Close ends n y v) :
    Close ends (m + n) x v := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  exact ⟨w.append w', by rw [SimpleGraph.Walk.length_append]; omega⟩

theorem Close.mono {m n : ℕ} (hmn : m ≤ n) {x y : V} (h : Close ends m x y) : Close ends n x y := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, hw.trans hmn⟩

theorem close_mirror (h : E × Bool) : Close ends 1 (endOf ends h) (endOf ends (mirror h)) := by
  by_cases heq : endOf ends h = endOf ends (mirror h)
  · rw [← heq]; exact .refl _ _
  · have hadj : (LabelledCycles.graph ends (univ : Finset E)).Adj (endOf ends h)
        (endOf ends (mirror h)) := by
      refine ⟨heq, h.1, mem_univ _, ?_⟩
      obtain ⟨e, b⟩ := h
      cases b
      · rfl
      · exact Sym2.eq_swap
    exact ⟨.cons hadj .nil, le_rfl⟩

theorem close_of_dist {n : ℕ} {x y : V}
    (h : (LabelledCycles.graph ends (univ : Finset E)).Reachable x y)
    (hn : (LabelledCycles.graph ends (univ : Finset E)).dist x y ≤ n) : Close ends n x y := by
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
  exact ⟨w, by omega⟩

theorem dist_le_of_close {n : ℕ} {x y : V} (h : Close ends n x y) :
    (LabelledCycles.graph ends (univ : Finset E)).dist x y ≤ n := by
  obtain ⟨w, hw⟩ := h
  exact (SimpleGraph.dist_le w).trans hw

end Close

open Classical in
variable (ends O num) in
/-- **The local decoder**: `3R` rounds of union-find growth on the syndrome within distance `6R`. -/
noncomputable def localCorr (R : ℕ) (σ : V → F2) (e : E) : F2 :=
  corrAt ends O num (fun v => if Close ends (6 * R) (ends e).1 v then σ v else 0) ∅ (3 * R) e

/-- The correction of an edge depends on the syndrome within distance `6R`. -/
theorem localCorr_congr {R : ℕ} {σ σ' : V → F2} {e : E}
    (h : ∀ v, Close ends (6 * R) (ends e).1 v → σ v = σ' v) :
    localCorr ends O num R σ e = localCorr ends O num R σ' e := by
  unfold localCorr
  congr 1
  funext v
  split_ifs with hv
  · exact h v hv
  · rfl

variable (ends O) in
/-- There is a connected set of more than `R` edges, at least one tenth of them in `Φ`. -/
def Dense (R : ℕ) (Φ : Finset E) : Prop :=
  ∃ T : Finset E, R + 1 ≤ #T ∧ (edgeGraph ends O).IsConnectedFinset T ∧ #T ≤ 10 * #(T ∩ Φ)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidablePred O] in
theorem Dense.mono {R : ℕ} {Φ Φ' : Finset E} (hΦ : Φ ⊆ Φ') (h : Dense ends O R Φ) :
    Dense ends O R Φ' := by
  obtain ⟨T, h1, h2, h3⟩ := h
  exact ⟨T, h1, h2, h3.trans (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter_left hΦ)))⟩

/-- **Without a dense connected set the local decoder agrees with the union-find decoder.** -/
theorem localCorr_eq_ufCorr (hO : ∀ v, ¬ O v) {R : ℕ} {z : E → F2}
    (h : ¬ Dense ends O R (faults z ∅)) (e : E) :
    localCorr ends O num R (relBd ends O z) e = ufCorr ends O num (relBd ends O z) ∅ e := by
  by_cases hr : rounds ends O z ∅ ≤ 3 * R
  · unfold localCorr Automaton.ufCorr
    rw [← grownAt_eq_of_rounds_le hr]
    refine (corrAt_congr fun y hy => ?_).symm
    have hreach : (LabelledCycles.graph ends univ).Reachable (ends e).1 y := by
      generalize 3 * R = n at hy
      generalize (ends e).1 = x at hy
      induction hy with
      | base h => exact h.mono (graph_mono (subset_univ _))
      | step _ h _ ih =>
        exact ((h.mono (graph_mono (subset_univ _))).trans (endOf_reachable (mem_univ _))).trans ih
    rw [ite_eq_left]
    refine close_of_dist hreach ?_
    by_contra hdist
    obtain ⟨A, h1, h2, h3⟩ := exists_witness_of_hop hO hy (by omega) (by omega)
    exact h ⟨A, by omega, h2, h3⟩
  · obtain ⟨A, h1, h2, h3⟩ := exists_witness_of_lt_rounds (not_le.1 hr)
    exact absurd ⟨A, by omega, h2, by omega⟩ h

open Classical in
variable (ends) in
/-- The edges with an end within distance `n` of `v`. -/
noncomputable def nearEdges (n : ℕ) (v : V) : Finset E :=
  univ.filter fun e => ∃ b, Close ends n v (endOf ends (e, b))

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem mem_nearEdges {n : ℕ} {v : V} {e : E} :
    e ∈ nearEdges ends n v ↔ ∃ b, Close ends n v (endOf ends (e, b)) := by
  classical
  simp [nearEdges]

variable (ends O) in
/-- The vertex `v` is bad for the faults `Φ`: there is a dense connected set, already with the
faults within distance `7R + 1` of `v`. -/
def BadAt (R : ℕ) (Φ : Finset E) (v : V) : Prop :=
  Dense ends O R (Φ ∩ nearEdges ends (7 * R + 1) v)

variable (ends O num) in
/-- The residual error of the local decoder. -/
noncomputable def residual (R : ℕ) (z : E → F2) : E → F2 :=
  z + localCorr ends O num R (relBd ends O z)

omit [Fintype V] [DecidableEq E] in
/-- The syndrome at `u` depends on the errors on the edges at `u`. -/
theorem relBd_congr_at (hO : ∀ v, ¬ O v) {z z' : E → F2} {u : V}
    (h : ∀ g : E × Bool, endOf ends g = u → z g.1 = z' g.1) :
    relBd ends O z u = relBd ends O z' u := by
  have hb : ∀ c : E → F2, relBd ends O c u = bd ends c u := fun c => by
    rw [relBd_eq_ite, ite_eq_right (hO u)]
  rw [hb, hb, bd_apply, bd_apply]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : ∃ b, endOf ends (e, b) = u
  · obtain ⟨b, hb⟩ := he
    rw [h (e, b) hb]
  · push Not at he
    have h3 : (ends e).1 ≠ u := he false
    have h4 : (ends e).2 ≠ u := he true
    simp [EndpointPairing.mark, h3.symm, h4.symm]

/-- Two errors that agree near `v` have the same residual error on the edges at vertices within
distance `R` of `v`. -/
theorem residual_congr (hO : ∀ v, ¬ O v) {R : ℕ} {z z' : E → F2} {v : V}
    (h : ∀ e ∈ nearEdges ends (7 * R + 1) v, z e = z' e) {g : E × Bool}
    (hg : Close ends R v (endOf ends g)) :
    residual ends O num R z g.1 = residual ends O num R z' g.1 := by
  have h1 : Close ends (R + 1) v (ends g.1).1 := by
    obtain ⟨e, b⟩ := g
    cases b
    · exact Close.mono (Nat.le_succ R) hg
    · exact hg.trans (close_mirror (e, true))
  have h2 : z g.1 = z' g.1 := h _ (mem_nearEdges.2 ⟨g.2, hg.mono (by omega)⟩)
  have h3 : localCorr ends O num R (relBd ends O z) g.1 =
      localCorr ends O num R (relBd ends O z') g.1 := localCorr_congr fun u hu =>
    relBd_congr_at hO fun g' hg' => h _ (mem_nearEdges.2 ⟨g'.2, by
      have h4 : endOf ends (g'.1, g'.2) = u := hg'
      rw [h4]
      exact (h1.trans hu).mono (by omega)⟩)
  change z g.1 + _ = z' g.1 + _
  rw [h2, h3]

/-- **The residual error is confined near vertices that are not bad.** A vertex joined to such a
vertex `v` by edges of the residual error is within distance `R` of `v`, and there is no syndrome
at it. -/
theorem close_of_not_bad (hO : ∀ v, ¬ O v) (hnum : Function.Injective num) {R : ℕ} {z : E → F2}
    {Φ : Finset E} (hz : ∀ e, z e ≠ 0 → e ∈ Φ) {v : V} (hv : ¬ BadAt ends O R Φ v) {y : V}
    (hy : (LabelledCycles.graph ends (univ.filter (residual ends O num R z · ≠ 0))).Reachable
      v y) :
    Close ends R v y ∧ relBd ends O (residual ends O num R z) y = 0 := by
  classical
  set z' : E → F2 := fun e => if e ∈ nearEdges ends (7 * R + 1) v then z e else 0 with hz'
  have hagree : ∀ e ∈ nearEdges ends (7 * R + 1) v, z e = z' e := fun e he =>
    (ite_eq_left he).symm
  have hf : faults z' ∅ ⊆ Φ ∩ nearEdges ends (7 * R + 1) v := fun e he => by
    have h1 : z' e ≠ 0 := by simpa [faults] using he
    have h2 : e ∈ nearEdges ends (7 * R + 1) v := by
      by_contra h; exact h1 (ite_eq_right h)
    exact mem_inter.2 ⟨hz e (by rwa [hagree e h2]), h2⟩
  have hdense : ¬ Dense ends O R (faults z' ∅) := fun h => hv (h.mono hf)
  have hres : residual ends O num R z' = z' + ufCorr ends O num (relBd ends O z') ∅ := by
    unfold residual
    rw [funext (localCorr_eq_ufCorr (num := num) hO hdense)]
  have hsupp : ∀ e, residual ends O num R z' e ≠ 0 →
      e ∈ ufErasure ends O (relBd ends O z') ∅ ∨ z' e ≠ 0 := fun e he => by
    by_contra h
    push Not at h
    refine he ?_
    rw [hres, Pi.add_apply, h.2, zero_add]
    exact supp_mono tree_subset corr_fix_mem e h.1
  -- the walk stays near `v`
  have key : ∀ y u, (LabelledCycles.graph ends
      (univ.filter (residual ends O num R z · ≠ 0))).Walk y u → u = v → Close ends R v y ∧
      (LabelledCycles.graph ends (univ.filter (residual ends O num R z' · ≠ 0))).Reachable
        v y := by
    intro y u w
    induction w with
    | nil => rintro rfl; exact ⟨.refl _ _, .refl _⟩
    | cons hadj _ ih =>
      intro hu
      obtain ⟨h1, h2⟩ := ih hu
      obtain ⟨g, hg, h3, h4⟩ := exists_half_of_adj hadj
      subst h3 h4
      have h5 : g.1 ∈ univ.filter (residual ends O num R z' · ≠ 0) := by
        rw [mem_filter, ← residual_congr (num := num) hO hagree h1]
        exact mem_filter.1 hg
      have h6 := h2.trans (endOf_reachable h5)
      refine ⟨?_, h6⟩
      refine close_of_dist (h6.mono (graph_mono (subset_univ _))) ?_
      by_contra hdist
      obtain ⟨T, h7, h8, h9⟩ := exists_witness_of_residual (ends := ends) (z := z') (ε := ∅) hO
        (fun e he => hsupp e (mem_filter.1 he).2) h6 (by omega)
      exact hdense ⟨T, by omega, h8, by omega⟩
  obtain ⟨w⟩ := hy.symm
  obtain ⟨h1, -⟩ := key y v w rfl
  refine ⟨h1, ?_⟩
  rw [relBd_congr_at hO fun g hg => residual_congr (num := num) hO hagree (hg ▸ h1), hres, map_add]
  have h2 : relBd ends O (ufCorr ends O num (relBd ends O z') ∅) = relBd ends O z' := by
    rw [← run_out_final hnum 0 0 le_rfl]
    exact relBd_run_out hnum 0 0 le_rfl _ _
  rw [h2, F2.vec_add_self]
  rfl

/-- **The residual error is again an error on bad vertices**, up to cycles of small radius. Let `S`
contain all cycles within distance `R` of a vertex. Then the residual error is the sum of an element
of `S` without syndrome and of a vector supported on edges with two bad ends. -/
theorem exists_residual (hO : ∀ v, ¬ O v) (hnum : Function.Injective num) {R : ℕ} {z : E → F2}
    {Φ : Finset E} (hz : ∀ e, z e ≠ 0 → e ∈ Φ) {S : Submodule F2 (E → F2)}
    (hS : ∀ c, relBd ends O c = 0 → (∃ v, ∀ e, c e ≠ 0 → Close ends R v (ends e).1) → c ∈ S) :
    ∃ z₁ : E → F2, (∀ e, z₁ e ≠ 0 → ∀ b, BadAt ends O R Φ (endOf ends (e, b))) ∧
      residual ends O num R z + z₁ ∈ S ∧
      relBd ends O z₁ = relBd ends O (residual ends O num R z) := by
  classical
  set w := residual ends O num R z with hw
  set G := LabelledCycles.graph ends (univ.filter (w · ≠ 0)) with hG
  -- the components with a vertex that is not bad
  set good : V → Prop := fun y => ∃ v, ¬ BadAt ends O R Φ v ∧ G.Reachable v y with hgood
  have hedge : ∀ e, w e ≠ 0 → G.Reachable (ends e).1 (ends e).2 := fun e he =>
    endOf_reachable (h := (e, false)) (mem_filter.2 ⟨mem_univ _, he⟩)
  -- the part of the residual in one component
  set part : V → E → F2 := fun u e => if G.Reachable u (ends e).1 then w e else 0 with hpart
  have hpart_bd : ∀ u, good u → relBd ends O (part u) = 0 := by
    rintro u ⟨v, hv, hvu⟩
    funext y
    by_cases hy : G.Reachable u y
    · rw [Pi.zero_apply, ← (close_of_not_bad hO hnum hz hv (hvu.trans hy)).2]
      refine relBd_congr_at hO fun g hg => ?_
      by_cases h0 : w g.1 = 0
      · simp only [hpart, h0, ite_self]; exact h0.symm
      · refine ite_eq_left (hy.trans ?_)
        obtain ⟨e, b⟩ := g
        subst hg
        cases b
        · exact .refl _
        · exact (hedge e h0).symm
    · have h1 : relBd ends O (part u) y = relBd ends O (0 : E → F2) y :=
        relBd_congr_at hO fun g hg => by
          by_cases h0 : w g.1 = 0
          · simp only [hpart, h0, ite_self]; rfl
          · refine ite_eq_right fun h => hy (h.trans ?_)
            obtain ⟨e, b⟩ := g
            subst hg
            cases b
            · exact .refl _
            · exact hedge e h0
      rw [h1, map_zero]
  have hpart_mem : ∀ u, good u → part u ∈ S := by
    intro u hu
    refine hS _ (hpart_bd u hu) ?_
    obtain ⟨v, hv, hvu⟩ := hu
    refine ⟨v, fun e he => ?_⟩
    have h1 : G.Reachable u (ends e).1 := by
      by_contra h; exact he (ite_eq_right h)
    exact (close_of_not_bad hO hnum hz hv (hvu.trans h1)).1
  -- the sum over the good components
  set comps : Finset G.ConnectedComponent :=
    univ.filter fun c => good c.out with hcomps
  have hout : ∀ y : V, G.Reachable (G.connectedComponentMk y).out y := fun y =>
    SimpleGraph.ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk y))
  have hsum : ∀ e, (∑ c ∈ comps, part c.out) e = if good (ends e).1 then w e else 0 := by
    intro e
    rw [Finset.sum_apply]
    by_cases hg : good (ends e).1
    · rw [ite_eq_left hg, sum_eq_single_of_mem (G.connectedComponentMk (ends e).1)
        (mem_filter.2 ⟨mem_univ _, ?_⟩) fun c _ hc => ?_]
      · exact ite_eq_left (hout _)
      · obtain ⟨v, hv, h⟩ := hg
        exact ⟨v, hv, h.trans (hout _).symm⟩
      · refine ite_eq_right fun h => hc ?_
        rw [← SimpleGraph.ConnectedComponent.sound h]
        exact (Quot.out_eq c).symm
    · rw [ite_eq_right hg]
      refine sum_eq_zero fun c hc => ite_eq_right fun h => hg ?_
      obtain ⟨v, hv, h'⟩ := (mem_filter.1 hc).2
      exact ⟨v, hv, h'.trans h⟩
  set c := ∑ c ∈ comps, part c.out with hc
  have hcS : c ∈ S := Submodule.sum_mem _ fun k hk => hpart_mem _ (mem_filter.1 hk).2
  have hc0 : relBd ends O c = 0 := by
    rw [hc, map_sum]
    exact sum_eq_zero fun k hk => hpart_bd _ (mem_filter.1 hk).2
  refine ⟨w + c, fun e he b => ?_, ?_, by rw [map_add, hc0, add_zero]⟩
  · rw [Pi.add_apply, hsum] at he
    have h1 : ¬ good (ends e).1 := fun h => he (by rw [ite_eq_left h, F2.add_self])
    rw [ite_eq_right h1, add_zero] at he
    by_contra hbad
    refine h1 ⟨_, hbad, ?_⟩
    cases b
    · exact .refl _
    · exact (hedge e he).symm
  · rw [← add_assoc, F2.vec_add_self, zero_add]
    exact hcS

end UnionFind
