/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind.Distance
import FTQCLean.FT.Counting.Peierls.Decoders

/-!
# Connected witnesses for failure and slow growth of the union-find decoder

Two edges are adjacent in `edgeGraph` if they share a vertex that is not open; so the open vertices
may have any degree, in particular all boundary edges may end in one boundary vertex. Write `ε` for
the erasure and `z` for the error.

* `exists_witness_of_active`: if some cluster is still odd after `t` rounds of growth by
  half-edges, there is a connected set `T` of edges that contains more than `t / 2` errors outside
  the erasure and of which at least a third are erased or in error.
* `exists_witness_of_fail`: if the decoder fails and every relative cycle outside the stabilizer
  space has weight at least `d ≥ 2`, there is a connected set `T` of at least `d` edges of which at
  least a sixth are erased or in error.
* `exists_tight_witness_of_fail`: in the same situation there is a connected set `T` containing `t`
  erased edges and `s` errors outside the erasure with `d ≤ t + 2s`, and with at most
  `10 (t + s)` edges. So the condition `t + 2s < d` of Theorem 1 of Delfosse–Nickerson holds
  locally: a failure needs `d ≤ t + 2s` within one connected set of comparable size.
-/

open Finset Peeling

namespace UnionFind

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

/-! ### Connected sets of edges -/

section EdgeGraph

/-- Two edges are adjacent if they share a vertex that is not open. -/
def edgeGraph (ends : E → V × V) (O : V → Prop) : SimpleGraph E where
  Adj e f := e ≠ f ∧ ∃ w, ¬ O w ∧ Inc ends e w ∧ Inc ends f w
  symm := ⟨fun _ _ ⟨h, w, hw, h1, h2⟩ => ⟨h.symm, w, hw, h2, h1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] [DecidableEq V] [DecidablePred O] in
theorem isUnionOfComponents_of_isolated {P : E → Prop} [DecidablePred P] {T : Finset E}
    (h : ∀ e ∈ T, ∀ f ∈ univ.filter P \ T, ¬ (edgeGraph ends O).Adj e f) :
    IsUnionOfComponents ends O P T := by
  intro e f w _ hf hw he' hf' heT
  by_contra hfT
  exact h e heT f (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hf⟩, hfT⟩)
    ⟨fun h => hfT (h ▸ heT), w, hw, he', hf'⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidablePred O] in
/-- The connected component of `e₀` among the edges satisfying `P`. -/
theorem exists_component [Finite E] {P : E → Prop} {e₀ : E} (h₀ : P e₀) :
    ∃ T : Finset E, (edgeGraph ends O).IsConnectedFinset T ∧ e₀ ∈ T ∧ (∀ e ∈ T, P e) ∧
      IsUnionOfComponents ends O P T := by
  classical
  have := Fintype.ofFinite E
  obtain ⟨T, hTP, hconn, hiso, hne⟩ :=
    (edgeGraph ends O).exists_isolated_connected_sum_ne_zero (univ.filter P)
      (fun e => if e = e₀ then (1 : ℕ) else 0) (by simp [h₀])
  refine ⟨T, hconn, ?_, fun e he => (mem_filter.1 (hTP he)).2, isUnionOfComponents_of_isolated hiso⟩
  by_contra h
  exact hne (sum_eq_zero fun e he => by
    have : e ≠ e₀ := fun h' => h (h' ▸ he)
    simp [this])

end EdgeGraph

attribute [local irreducible] ufErasure grownAt

/-! ### Witnesses -/

section Witness

variable {z : E → F2} {ε : Finset E}

/-- The faults: the erased edges and the support of the error. -/
def faults (z : E → F2) (ε : Finset E) : Finset E := ε ∪ univ.filter (z · ≠ 0)

theorem card_inter_faults (T : Finset E) :
    #(T ∩ faults z ε) = #(T ∩ ε) + #(T.filter (z · ≠ 0) \ ε) := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext e
    simp only [faults, mem_inter, mem_union, mem_filter, mem_univ, true_and, mem_sdiff]
    tauto
  · exact disjoint_left.2 fun e h1 h2 => (mem_sdiff.1 h2).2 (mem_inter.1 h1).2

/-- A set consisting of faults, of two sets of linked edges and of one more edge. -/
theorem card_le_of_linked {T A B : Finset E} {R : Finset E}
    (hT : ∀ e ∈ T, z e = 0 → e ∉ ε → e ∈ A ∨ e ∈ B ∨ e ∈ R) :
    #T ≤ #(T ∩ faults z ε) + #((A \ ε).filter (z · = 0)) + #((B \ ε).filter (z · = 0)) + #R := by
  have h : T ⊆ (((T ∩ faults z ε) ∪ (A \ ε).filter (z · = 0)) ∪ (B \ ε).filter (z · = 0)) ∪ R := by
    intro e he
    by_cases hε : e ∈ ε
    · simp [faults, he, hε]
    by_cases hz : z e = 0
    · rcases hT e he hz hε with h | h | h <;> simp [h, hz, hε]
    · simp [faults, he, hz]
  refine (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
  exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)

/-- **Slow growth has a dense connected witness.** If some cluster is odd after `t` rounds, there
is a connected set `T` of edges, at least a third of them faults, with more than `t / 2` errors
outside the erasure. -/
theorem exists_witness_of_active {t : ℕ} {v : V}
    (hact : IsActive O (relBd ends O z) (cluster ends (grownAt ends O (relBd ends O z) ε t) v)) :
    ∃ T : Finset E, (edgeGraph ends O).IsConnectedFinset T ∧
      #T ≤ 3 * #(T ∩ faults z ε) ∧ t < 2 * #(T.filter (z · ≠ 0) \ ε) := by
  classical
  obtain ⟨F, hF, hsD, hs⟩ := exists_growthForest_errors ends O z ε
  obtain ⟨C, hC, hCz⟩ := hsD.2 z fun e he => by
    by_contra h
    exact he (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩))
  have hFU : ∀ e ∈ F, z e = 0 → e ∈ ufErasure ends O (relBd ends O z) ε := fun e he hze =>
    (mem_union.1 (hsD.1 he)).resolve_right fun h => (mem_filter.1 h).2 hze
  -- an edge of the correction leaves the odd cluster
  obtain ⟨f, hf, hCf⟩ : ∃ f, Crosses ends
      (cluster ends (grownAt ends O (relBd ends O z) ε t) v) f ∧ C f ≠ 0 := by
    have h1 : ∑ w ∈ cluster ends (grownAt ends O (relBd ends O z) ε t) v,
        relBd ends O C w = 1 := by rw [hCz]; exact hact.2
    rw [sum_relBd_eq hact.1] at h1
    obtain ⟨f, hf, hne⟩ := exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    exact ⟨f, (mem_filter.1 hf).2, hne⟩
  set L := Linked ends O (grownAt ends O (relBd ends O z) ε) F C 0 with hL
  obtain ⟨T, hconn, hfT, hTP, hT⟩ := exists_component (ends := ends) (O := O)
    (P := fun e => L e ∨ z e ≠ 0) (e₀ := f) (Or.inl (.corr hCf))
  have h1 := card_linked_le hF hFU hs hC hCz (Submodule.zero_mem _) (B := ∅)
    (fun v h => absurd (by simp) h) hT (fun _ h => Or.inl h) (fun _ h => Or.inr h)
  have h2 := rounds_lt hs hCz hT (fun _ h => Or.inl h) (fun _ h => Or.inr h) hact
    (mem_linkedIn.2 ⟨hfT, .corr hCf⟩) hf
  have h3 := card_inter_faults (z := z) (ε := ε) T
  have h4 := card_le_of_linked (z := z) (ε := ε) (T := T) (A := linkedIn ends O z ε F C 0 T)
    (B := ∅) (R := ∅) fun e he hze _ =>
      Or.inl (mem_linkedIn.2 ⟨he, (hTP e he).resolve_right fun h => h hze⟩)
  simp only [card_empty, empty_sdiff, filter_empty] at h1 h4
  exact ⟨T, hconn, by omega, h2⟩

omit [Fintype V] in
/-- The path of `e₀` in the forest lies in the component of `e₀`. -/
theorem cycleEdges_subset {F T : Finset E} {p : E → F2} {e₀ : E} {P : E → Prop}
    (hF : IsForest ends O F) (hp : p ∈ supp F)
    (hrel : relBd ends O p = relBd ends O (Pi.single e₀ 1)) (hpP : ∀ e, p e ≠ 0 → P e)
    (he₀ : P e₀) (he₀T : e₀ ∈ T) (hT : IsUnionOfComponents ends O P T) :
    ∀ e ∈ cycleEdges p e₀, e ∈ T := by
  have hpT : (T.piecewise p 0 : E → F2) = p := by
    refine hF.eq_of_relBd_eq (fun e he => ?_) hp ?_
    · by_cases h : e ∈ T <;> simp [h, hp e he]
    · rw [relBd_component_eq hT hpP (fun e he => by
          by_cases h : e = e₀
          · exact h ▸ he₀
          · exact absurd (by simp [h]) he) hrel, hrel]
      congr 1
      funext e
      by_cases h : e = e₀
      · subst h; simp [he₀T]
      · by_cases h' : e ∈ T <;> simp [h, h']
  intro e he
  rcases mem_cycleEdges.1 he with rfl | he
  · exact he₀T
  · by_contra h
    exact he (by rw [← hpT]; simp [h])

omit [Fintype V] in
/-- A vector with the boundary of one edge has its boundary inside the ends of the edge. -/
theorem mem_ends_of_relBd {p : E → F2} {e₀ : E}
    (hrel : relBd ends O p = relBd ends O (Pi.single e₀ 1)) (v : V) (hv : relBd ends O p v ≠ 0) :
    v ∈ ({(ends e₀).1, (ends e₀).2} : Finset V) := by
  rw [hrel, relBd_eq_ite, bd_single] at hv
  by_contra h
  simp only [mem_insert, mem_singleton, not_or] at h
  exact hv (by simp [EndpointPairing.mark, h.1, h.2])

/-- **Failure has a dense connected witness.** Let every relative cycle of weight less than `d`
lie in the stabilizer space `S`, where `d ≥ 2`. If the union-find decoder fails on the error `z`
and the erasure `ε`, there is a connected set `T` of at least `d` edges, at least a sixth of them
faults. -/
theorem exists_witness_of_fail {S : Submodule F2 (E → F2)} {d : ℕ} (hd2 : 2 ≤ d)
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {F₀ : Finset E} (hF₀ : IsForest ends O F₀)
    (hs₀ : Spans ends O (ufErasure ends O (relBd ends O z) ε) F₀) {σ' : V → F2} {C₀ : E → F2}
    (hrun : Run ends O (F₀, relBd ends O z, 0) (∅, σ', C₀)) (hfail : z + C₀ ∉ S) :
    ∃ T : Finset E, (edgeGraph ends O).IsConnectedFinset T ∧ d ≤ #T ∧
      #T ≤ 6 * #(T ∩ faults z ε) := by
  classical
  obtain ⟨F, hF, hFU, hs, ⟨C, hC, hCz⟩, e₀, -, -, p, hp, hrel, hdG⟩ :=
    exists_cycle_of_fail hd hF₀ hs₀ hrun hfail
  set L := Linked ends O (grownAt ends O (relBd ends O z) ε) F C p with hL
  obtain ⟨T, hconn, he₀T, hTP, hT⟩ := exists_component (ends := ends) (O := O)
    (P := fun e => (L e ∨ z e ≠ 0) ∨ e = e₀) (e₀ := e₀) (Or.inr rfl)
  have hdT := hdG.trans (card_le_card (cycleEdges_subset
    (P := fun e => (L e ∨ z e ≠ 0) ∨ e = e₀) hF hp hrel
    (fun e he => Or.inl (Or.inl (.base he))) (Or.inr rfl) he₀T hT))
  have h1 := card_linked_le hF hFU hs hC hCz hp (mem_ends_of_relBd hrel) hT
    (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inl (Or.inr h))
  have h2 := Nat.mul_le_mul_right #(T.filter (z · ≠ 0) \ ε)
    (Nat.add_le_add_left (card_le_two (a := (ends e₀).1) (b := (ends e₀).2)) 2)
  have h3 := card_inter_faults (z := z) (ε := ε) T
  have h4 := card_le_of_linked (z := z) (ε := ε) (T := T) (A := linkedIn ends O z ε F C p T)
    (B := ∅) (R := {e₀}) fun e he hze _ => by
      rcases hTP e he with (h | h) | h
      · exact Or.inl (mem_linkedIn.2 ⟨he, h⟩)
      · exact absurd hze h
      · exact Or.inr (Or.inr (mem_singleton.2 h))
  simp only [card_empty, empty_sdiff, filter_empty, card_singleton] at h4
  exact ⟨T, hconn, hdT, by omega⟩

/-- **Failure needs `d ≤ t + 2s` locally.** Let every relative cycle of weight less than `d` lie in
the stabilizer space `S`, where `d ≥ 1`. If the union-find decoder fails on the error `z` and the
erasure `ε`, there is a connected set `T` of edges that contains `t` erased edges and `s` errors
outside the erasure with `d ≤ t + 2s`, and that has at most `10 (t + s)` edges. -/
theorem exists_tight_witness_of_fail {S : Submodule F2 (E → F2)} {d : ℕ} (hd1 : 1 ≤ d)
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {F₀ : Finset E} (hF₀ : IsForest ends O F₀)
    (hs₀ : Spans ends O (ufErasure ends O (relBd ends O z) ε) F₀) {σ' : V → F2} {C₀ : E → F2}
    (hrun : Run ends O (F₀, relBd ends O z, 0) (∅, σ', C₀)) (hfail : z + C₀ ∉ S) :
    ∃ T : Finset E, (edgeGraph ends O).IsConnectedFinset T ∧
      d ≤ #(T ∩ ε) + 2 * #(T.filter (z · ≠ 0) \ ε) ∧
      #T ≤ 10 * (#(T ∩ ε) + #(T.filter (z · ≠ 0) \ ε)) := by
  classical
  obtain ⟨F, hF, hFU, hs, ⟨C, hC, hCz⟩, e₀, he₀F, he₀U, p, hp, hrel, hdG⟩ :=
    exists_cycle_of_fail hd hF₀ hs₀ hrun hfail
  -- if `e₀` was completed inside an active cluster, a path `q` to an edge of `C` leaving it
  obtain ⟨q, hq, B, hB2, hB, hspecial⟩ : ∃ q ∈ supp F, ∃ B : Finset V, #B ≤ 2 ∧
      (∀ v, relBd ends O q v ≠ 0 → v ∈ B) ∧ (e₀ ∈ ε ∨ z e₀ ≠ 0 ∨
        2 ≤ ∑ t ∈ range (Fintype.card (E × Bool)), activity ends O (relBd ends O z) ε t e₀ ∨
        ∃ t < Fintype.card (E × Bool),
          (ends e₀).2 ∈ cluster ends (grownAt ends O (relBd ends O z) ε t) (ends e₀).1 ∧
          IsActive O (relBd ends O z)
            (cluster ends (grownAt ends O (relBd ends O z) ε t) (ends e₀).1) ∧
          ∃ f, C f ≠ 0 ∧
            Crosses ends (cluster ends (grownAt ends O (relBd ends O z) ε t) (ends e₀).1) f ∧
            ∃ x ∈ cluster ends (grownAt ends O (relBd ends O z) ε t) (ends e₀).1, Inc ends f x ∧
              q ∈ supp (F ∩ grownAt ends O (relBd ends O z) ε t) ∧
              relBd ends O q = EndpointPairing.mark (ends e₀).1 x) := by
    by_cases h1 : e₀ ∈ ε
    · exact ⟨0, Submodule.zero_mem _, ∅, by simp, fun v h => absurd (by simp) h, Or.inl h1⟩
    by_cases h2 : z e₀ ≠ 0
    · exact ⟨0, Submodule.zero_mem _, ∅, by simp, fun v h => absurd (by simp) h,
        Or.inr (Or.inl h2)⟩
    by_cases h3 : 2 ≤ ∑ t ∈ range (Fintype.card (E × Bool)),
        activity ends O (relBd ends O z) ε t e₀
    · exact ⟨0, Submodule.zero_mem _, ∅, by simp, fun v h => absurd (by simp) h,
        Or.inr (Or.inr (Or.inl h3))⟩
    have h4 := he₀U (not_not.1 h2)
    rw [← grownAt_card] at h4
    obtain ⟨t, ht, hcl, hact⟩ := exists_round_of_activity_lt h4 h1 (not_le.1 h3)
    obtain ⟨f, hf, hCf⟩ : ∃ f, Crosses ends
        (cluster ends (grownAt ends O (relBd ends O z) ε t) (ends e₀).1) f ∧ C f ≠ 0 := by
      have h5 : ∑ w ∈ cluster ends (grownAt ends O (relBd ends O z) ε t) (ends e₀).1,
          relBd ends O C w = 1 := by rw [hCz]; exact hact.2
      rw [sum_relBd_eq hact.1] at h5
      obtain ⟨f, hf, hne⟩ := exists_ne_zero_of_sum_ne_zero (h5.trans_ne one_ne_zero)
      exact ⟨f, (mem_filter.1 hf).2, hne⟩
    obtain ⟨x, hx, hfx, -⟩ := exists_inner hf
    obtain ⟨q, hq, hqrel⟩ := exists_path hs hact.1 (self_mem_cluster _ _) hx
    refine ⟨q, supp_mono inter_subset_left hq, {(ends e₀).1, x}, card_le_two, fun v hv => ?_,
      Or.inr (Or.inr (Or.inr ⟨t, ht, hcl, hact, f, hCf, hf, x, hx, hfx, hq, hqrel⟩))⟩
    rw [hqrel] at hv
    by_contra h
    simp only [mem_insert, mem_singleton, not_or] at h
    exact hv (by simp [EndpointPairing.mark, h.1, h.2])
  set L := Linked ends O (grownAt ends O (relBd ends O z) ε) F C p with hL
  set L' := Linked ends O (grownAt ends O (relBd ends O z) ε) F C q with hL'
  obtain ⟨T, hconn, he₀T, hTP, hT⟩ := exists_component (ends := ends) (O := O)
    (P := fun e => (L e ∨ L' e) ∨ z e ≠ 0 ∨ e = e₀) (e₀ := e₀) (Or.inr (Or.inr rfl))
  have hGT := cycleEdges_subset (P := fun e => (L e ∨ L' e) ∨ z e ≠ 0 ∨ e = e₀) hF hp hrel
    (fun e he => Or.inl (Or.inl (.base he))) (Or.inr (Or.inr rfl)) he₀T hT
  have hcyc := card_cycle_le hF hFU hs hCz hp he₀F hrel hT (fun _ h => Or.inl (Or.inl h))
    (fun _ h => Or.inr (Or.inl h)) hGT (by
      rcases hspecial with h | h | h |
        ⟨t, ht, hcl, hact, f, hCf, hf, x, hx, hfx, hqF, hqrel⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · refine Or.inr (Or.inr (Or.inr ⟨t, ht, hcl, _, hact, ?_⟩))
        have hfT : f ∈ T := mem_component_of_path hT hact.1 (self_mem_cluster _ _) hx hqF hqrel
          (fun e he => Or.inl (Or.inr (.base he))) (Or.inr (Or.inr rfl))
          (Or.inl (Or.inl (.corr hCf))) (Or.inl rfl) hfx he₀T
        exact exists_error_of_active hs hT (fun _ h => Or.inl (Or.inl h))
          (fun _ h => Or.inr (Or.inl h)) hCz hact (.corr hCf) hf hfT)
  have h1 := card_linked_le hF hFU hs hC hCz hp (mem_ends_of_relBd hrel) hT
    (fun _ h => Or.inl (Or.inl h)) (fun _ h => Or.inr (Or.inl h))
  have h2 := Nat.mul_le_mul_right #(T.filter (z · ≠ 0) \ ε)
    (Nat.add_le_add_left (card_le_two (a := (ends e₀).1) (b := (ends e₀).2)) 2)
  have h1' := card_linked_le hF hFU hs hC hCz hq hB hT
    (fun _ h => Or.inl (Or.inr h)) (fun _ h => Or.inr (Or.inl h))
  have h2' := Nat.mul_le_mul_right #(T.filter (z · ≠ 0) \ ε) (Nat.add_le_add_left hB2 2)
  have h3 := card_inter_faults (z := z) (ε := ε) T
  have h4 := card_le_of_linked (z := z) (ε := ε) (T := T) (A := linkedIn ends O z ε F C p T)
    (B := linkedIn ends O z ε F C q T) (R := {e₀}) fun e he hze _ => by
      rcases hTP e he with (h | h) | h | h
      · exact Or.inl (mem_linkedIn.2 ⟨he, h⟩)
      · exact Or.inr (Or.inl (mem_linkedIn.2 ⟨he, h⟩))
      · exact absurd hze h
      · exact Or.inr (Or.inr (mem_singleton.2 h))
  rw [card_singleton] at h4
  have h5 := card_inter_add_card_sdiff (cycleEdges p e₀) ε
  have h6 := card_le_card (inter_subset_inter_right (u := ε) hGT)
  exact ⟨T, hconn, by omega, by omega⟩

end Witness

end UnionFind
