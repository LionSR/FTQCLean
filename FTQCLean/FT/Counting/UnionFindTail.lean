/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFindWitness
import FTQCLean.FT.Counting.FractionPeierls

/-!
# Exponential suppression and logarithmic growth time of the union-find decoder

The union-find decoder of Delfosse–Nickerson on any detector graph of bounded degree, with open
vertices, for a mixture of erasures and Pauli errors. Two edges are adjacent in `edgeGraph` if
they share a vertex that is not open; so the open vertices may have any degree, in particular all
boundary edges may end in one boundary vertex.

The deterministic part uses the local accounting of `FTQCLean/Binary/UnionFindWitness.lean`.
Write `Φ` for the union of the erasure and the support of the error.

* `exists_witness_of_active`: if some cluster is still odd after `t` rounds of growth by
  half-edges, there is a connected set `T` of edges with more than `t / 3` edges of which at
  least a quarter are in `Φ`.
* `exists_witness_of_fail`: if the decoder fails and every relative cycle outside the stabilizer
  space has weight at least `d ≥ 2`, there is a connected set `T` of at least `d` edges of which at
  least one eighth are in `Φ`.

Counting connected sets gives, for local stochastic noise and with `|E|` the number of edges and
`Δ` the degree of `edgeGraph`,

* `prob_uf_fail_le`: failure probability at most `|E|/(eΔ) · r^d / (1 - r)` with `r = 2eΔ q`, if
  the rate is at most `q^8`;
* `prob_uf_rounds_le`: probability that the growth takes more than `t` rounds at most
  `|E|/(eΔ) · r^(t/3 + 1) / (1 - r)`, if the rate is at most `q^4`.

So the number of rounds is `O(log |E|)` with high probability and in expectation.

## Comparison with the source

Yoshida, Lake and Yamasaki, *Proof of a finite threshold for the union-find decoder*,
arXiv:2602.20238, Theorem 1, prove a logical error rate `(p/p_th)^Ω(d^(η / log log d))` for the
rotated surface code under circuit-level local stochastic noise, and Theorem 2 a mean parallel
runtime `exp O(log log n · log log log n)`. The statements here are stronger in the exponent
(`Ω(d)`) and in the number of growth rounds (`O(log n)`), and hold for every bounded-degree
detector graph and for errors mixed with erasures. They concern the growth by half-edges of
Algorithm 1 of Delfosse–Nickerson with all edges of the same length. The constants are not
optimized: the thresholds implied here are far below the values found by simulation. A parallel
running time is not formalized, only the number of rounds of growth.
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

omit [Fintype V] [DecidableEq V] [DecidablePred O] in
theorem errors_subset_faults (T : Finset E) :
    T.filter (z · ≠ 0) \ ε ⊆ T ∩ faults z ε := fun e he => by
  obtain ⟨h1, -⟩ := mem_sdiff.1 he
  obtain ⟨h1, h2⟩ := mem_filter.1 h1
  exact mem_inter.2 ⟨h1, mem_union_right _ (mem_filter.2 ⟨mem_univ _, h2⟩)⟩

variable (ends O z ε) in
/-- The growth forest realises every boundary realised in the grown erasure, in particular the
syndrome of the error. -/
theorem exists_growthForest_realising :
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

/-- **Slow growth has a dense connected witness.** If some cluster is odd after `t` rounds, there
is a connected set `T` of edges, at least a quarter of them faults, with more than `t / 3`
faults. -/
theorem exists_witness_of_active {t : ℕ} {v : V}
    (hact : IsActive O (relBd ends O z) (cluster ends (grownAt ends O (relBd ends O z) ε t) v)) :
    ∃ T : Finset E, (edgeGraph ends O).IsConnectedFinset T ∧
      #T ≤ 4 * #(T ∩ faults z ε) ∧ t < 3 * #(T ∩ faults z ε) := by
  classical
  obtain ⟨F, hF, hFU, hs, -, C, hC, hCz⟩ := exists_growthForest_realising ends O z ε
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
  have h1 := two_mul_card_linked_le hF hFU hs hC hCz (Submodule.zero_mem _) (B := ∅)
    (fun v h => absurd (by simp) h) hT (fun _ h => Or.inl h) (fun _ h => Or.inr h)
  have h2 := rounds_lt hs hCz hT (fun _ h => Or.inl h) (fun _ h => Or.inr h) hact
    (mem_linkedIn.2 ⟨hfT, .corr hCf⟩) hf
  have h3 := card_le_card (errors_subset_faults (z := z) (ε := ε) T)
  have h4 : T ⊆ (T ∩ faults z ε) ∪ (linkedIn ends O z ε F C 0 T \ ε) := by
    intro e he
    by_cases hef : e ∈ faults z ε
    · exact mem_union_left _ (mem_inter.2 ⟨he, hef⟩)
    · simp only [faults, mem_union, mem_filter, mem_univ, true_and, not_or] at hef
      exact mem_union_right _ (mem_sdiff.2
        ⟨mem_linkedIn.2 ⟨he, (hTP e he).resolve_right hef.2⟩, hef.1⟩)
  have h5 := (card_le_card h4).trans (card_union_le _ _)
  rw [card_empty] at h1
  exact ⟨T, hconn, by omega, by omega⟩

/-- A connected witness around a path of the growth forest: `p` is a vector supported in the
growth forest whose boundary has at most two vertices, and `T` a component of the linked edges, the
error and one more edge `e₀`. -/
theorem card_component_le {F T : Finset E} {C p : E → F2} {e₀ : E} (hF : IsForest ends O F)
    (hFU : F ⊆ ufErasure ends O (relBd ends O z) ε)
    (hs : ∀ t, Spans ends O (grownAt ends O (relBd ends O z) ε t)
      (F ∩ grownAt ends O (relBd ends O z) ε t))
    (hC : C ∈ supp F) (hCz : relBd ends O C = relBd ends O z) (hp : p ∈ supp F) {B : Finset V}
    (hB : ∀ v, relBd ends O p v ≠ 0 → v ∈ B) (hB2 : #B ≤ 2)
    (hTP : ∀ e ∈ T, (Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e ∨ z e ≠ 0) ∨
      e = e₀)
    (hT : IsUnionOfComponents ends O (fun e =>
      (Linked ends O (grownAt ends O (relBd ends O z) ε) F C p e ∨ z e ≠ 0) ∨ e = e₀) T) :
    #T ≤ 7 * #(T ∩ faults z ε) + 1 := by
  classical
  have h1 := two_mul_card_linked_le hF hFU hs hC hCz hp hB hT (fun _ h => Or.inl (Or.inl h))
    (fun _ h => Or.inl (Or.inr h))
  have h3 := card_le_card (errors_subset_faults (z := z) (ε := ε) T)
  have h4 : T ⊆ ((T ∩ faults z ε) ∪ (linkedIn ends O z ε F C p T \ ε)) ∪ {e₀} := by
    intro e he
    by_cases hef : e ∈ faults z ε
    · exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨he, hef⟩))
    · simp only [faults, mem_union, mem_filter, mem_univ, true_and, not_or] at hef
      rcases hTP e he with (h | h) | h
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.2
          ⟨mem_linkedIn.2 ⟨he, h⟩, hef.1⟩))
      · exact absurd h hef.2
      · exact mem_union_right _ (mem_singleton.2 h)
  have h5 := (card_le_card h4).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [card_singleton] at h5
  have h6 : (2 + #B) * (3 * #(T.filter (z · ≠ 0) \ ε)) ≤
      4 * (3 * #(T.filter (z · ≠ 0) \ ε)) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Failure has a dense connected witness.** Let every relative cycle of weight less than `d`
lie in the stabilizer space `S`, where `d ≥ 2`. If the union-find decoder fails on the error `z`
and the erasure `ε`, there is a connected set `T` of at least `d` edges, at least one eighth of
them faults. -/
theorem exists_witness_of_fail {S : Submodule F2 (E → F2)} {d : ℕ} (hd2 : 2 ≤ d)
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    {F₀ : Finset E} (hF₀ : IsForest ends O F₀)
    (hs₀ : Spans ends O (ufErasure ends O (relBd ends O z) ε) F₀) {σ' : V → F2} {C₀ : E → F2}
    (hrun : Run ends O (F₀, relBd ends O z, 0) (∅, σ', C₀)) (hfail : z + C₀ ∉ S) :
    ∃ T : Finset E, (edgeGraph ends O).IsConnectedFinset T ∧ d ≤ #T ∧
      #T ≤ 8 * #(T ∩ faults z ε) := by
  classical
  obtain ⟨F, hF, hFU, hs, hreal, C, hC, hCz⟩ := exists_growthForest_realising ends O z ε
  obtain ⟨-, hC₀U, hC₀z⟩ := (uf_consistent hF₀ hs₀).2 σ' C₀ hrun
  by_cases hres : z + C ∈ S
  · -- some fundamental cycle of the growth forest is not in `S`
    choose! π hπF hπ using fun e (he : e ∈ ufErasure ends O (relBd ends O z) ε) =>
      hreal (Pi.single e 1) (single_mem_supp he 1)
    have hdec : C₀ = ∑ e ∈ ufErasure ends O (relBd ends O z) ε, C₀ e • Pi.single e (1 : F2) := by
      funext e
      rw [Finset.sum_apply]
      by_cases he : e ∈ ufErasure ends O (relBd ends O z) ε
      · rw [sum_eq_single_of_mem e he fun b _ hb => by simp [Ne.symm hb]]
        simp
      · rw [hC₀U e he]
        refine (sum_eq_zero fun b hb => ?_).symm
        have : e ≠ b := fun h => he (h ▸ hb)
        simp [this]
    have hCdec : C = ∑ e ∈ ufErasure ends O (relBd ends O z) ε, C₀ e • π e := by
      refine hF.eq_of_relBd_eq hC
        (Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (hπF e he)) ?_
      have h1 := congrArg (relBd ends O) hdec
      rw [hC₀z, map_sum] at h1
      refine hCz.trans (h1.trans ?_)
      rw [map_sum]
      exact sum_congr rfl fun e he => by rw [map_smul, map_smul, hπ e he]
    obtain ⟨e₀, he₀, hne⟩ : ∃ e ∈ ufErasure ends O (relBd ends O z) ε,
        Pi.single e (1 : F2) + π e ∉ S := by
      by_contra h
      push Not at h
      have h1 : C₀ + C ∈ S := by
        have h2 : C₀ + C = ∑ e ∈ ufErasure ends O (relBd ends O z) ε,
            C₀ e • (Pi.single e (1 : F2) + π e) := by
          simp only [smul_add, sum_add_distrib]
          rw [← hdec, ← hCdec]
        rw [h2]
        exact Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (h e he)
      refine hfail ?_
      have h2 : z + C₀ = (z + C) + (C₀ + C) := by
        calc z + C₀ = z + C₀ + (C + C) := by rw [F2.vec_add_self, add_zero]
          _ = _ := by abel
      rw [h2]
      exact Submodule.add_mem _ hres h1
    set p := π e₀
    have hpF : p ∈ supp F := hπF e₀ he₀
    have hprel : relBd ends O p = relBd ends O (Pi.single e₀ 1) := hπ e₀ he₀
    set L := Linked ends O (grownAt ends O (relBd ends O z) ε) F C p with hL
    obtain ⟨T, hconn, he₀T, hTP, hT⟩ := exists_component (ends := ends) (O := O)
      (P := fun e => (L e ∨ z e ≠ 0) ∨ e = e₀) (e₀ := e₀) (Or.inr rfl)
    -- the path lies in the component of `e₀`
    have hpT : (T.piecewise p 0 : E → F2) = p := by
      refine hF.eq_of_relBd_eq (fun e he => ?_) hpF ?_
      · by_cases h : e ∈ T <;> simp [h, hpF e he]
      · rw [relBd_component_eq hT (fun e he => Or.inl (Or.inl (.base he)))
          (fun e he => Or.inr (by
            by_contra h
            exact he (by simp [h]))) hprel, hprel]
        congr 1
        funext e
        by_cases h : e = e₀
        · subst h; simp [he₀T]
        · by_cases h' : e ∈ T <;> simp [h, h']
    have hsub : univ.filter ((Pi.single e₀ (1 : F2) + p : E → F2) · ≠ 0) ⊆ T := by
      intro e he
      by_contra heT
      have h1 : e ≠ e₀ := fun h => heT (h ▸ he₀T)
      have h2 : p e = 0 := by rw [← hpT]; simp [heT]
      exact (mem_filter.1 he).2 (by simp [h1, h2])
    have hdT : d ≤ #T := by
      refine le_trans ?_ (card_le_card hsub)
      by_contra h
      refine hne (hd _ ?_ (not_le.1 h))
      rw [map_add, hprel, F2.vec_add_self]
    have h1 := card_component_le (T := T) (e₀ := e₀) hF hFU hs hC hCz hpF
      (B := {(ends e₀).1, (ends e₀).2}) (fun v hv => by
        rw [hprel, relBd_eq_ite, bd_single] at hv
        by_contra h
        simp only [mem_insert, mem_singleton, not_or] at h
        exact hv (by simp [EndpointPairing.mark, h.1, h.2])) card_le_two hTP hT
    exact ⟨T, hconn, hdT, by omega⟩
  · -- some component of `z + C` is not in `S`
    set L := Linked ends O (grownAt ends O (relBd ends O z) ε) F C 0 with hL
    set P : E → Prop := fun e => L e ∨ z e ≠ 0 with hP
    have hsum : ∀ T : Finset E, ∑ e ∈ T, S.mkQ (Pi.single e ((z + C) e)) =
        S.mkQ (T.piecewise (z + C) 0) := by
      intro T
      rw [← map_sum]
      congr 1
      funext e
      rw [Finset.sum_apply]
      by_cases he : e ∈ T
      · rw [sum_eq_single_of_mem e he fun b _ hb => by simp [Ne.symm hb]]
        simp [he]
      · rw [sum_eq_zero fun b hb => ?_]
        · simp [he]
        · have : e ≠ b := fun h => he (h ▸ hb)
          simp [this]
    have hall : ((univ.filter P).piecewise (z + C) 0 : E → F2) = z + C := by
      funext e
      by_cases he : P e
      · simp [he]
      · have h1 : z e = 0 := by by_contra h; exact he (Or.inr h)
        have h2 : C e = 0 := by by_contra h; exact he (Or.inl (.corr h))
        simp [he, h1, h2]
    obtain ⟨T, hTP, hconn, hiso, hne⟩ :=
      (edgeGraph ends O).exists_isolated_connected_sum_ne_zero (univ.filter P)
        (fun e => S.mkQ (Pi.single e ((z + C) e))) (by
          rw [hsum, hall]
          exact fun h => hres ((Submodule.Quotient.mk_eq_zero S).1 h))
    have hT := isUnionOfComponents_of_isolated hiso
    rw [hsum] at hne
    have hcyc : relBd ends O (T.piecewise (z + C) 0) = 0 := by
      have h1 : (T.piecewise (z + C) 0 : E → F2) = T.piecewise z 0 + T.piecewise C 0 := by
        funext e; by_cases he : e ∈ T <;> simp [he]
      rw [h1, map_add, relBd_component_eq hT (fun e he => Or.inr he)
        (fun e he => Or.inl (.corr he)) hCz.symm, F2.vec_add_self]
    have hdT : d ≤ #T := by
      by_contra h
      refine hne ((Submodule.Quotient.mk_eq_zero S).2 (hd _ hcyc (lt_of_le_of_lt ?_ (not_le.1 h))))
      refine card_le_card fun e he => ?_
      by_contra heT
      exact (mem_filter.1 he).2 (by simp [heT])
    obtain ⟨e₁, he₁⟩ : T.Nonempty := card_pos.1 (by omega)
    have h1 := card_component_le (T := T) (e₀ := e₁) (p := 0) (B := ∅) hF hFU hs hC hCz
      (Submodule.zero_mem _) (fun v h => absurd (by simp) h) (by simp)
      (fun e he => Or.inl (mem_filter.1 (hTP he)).2)
      (fun e f w he hf hw he' hf' heT => ?_)
    · exact ⟨T, hconn, hdT, by omega⟩
    · have hPe : P e := (mem_filter.1 (hTP heT)).2
      rcases hf with hf | rfl
      · exact hT e f w hPe hf hw he' hf' heT
      · exact he₁

end Witness

/-! ### Probabilities -/

section Probability

variable (ends O) in
/-- The union-find decoder can **fail** on the fault set `Φ`: for some error `z` and erasure `ε`
with faults in `Φ`, some spanning forest of the grown erasure and some run of the peeling loop,
the residual error is not in the stabilizer space `S`. -/
def Fails (S : Submodule F2 (E → F2)) (Φ : Finset E) : Prop :=
  ∃ z ε, faults z ε ⊆ Φ ∧ ∃ F₀ σ' C₀, IsForest ends O F₀ ∧
    Spans ends O (ufErasure ends O (relBd ends O z) ε) F₀ ∧
    Run ends O (F₀, relBd ends O z, 0) (∅, σ', C₀) ∧ z + C₀ ∉ S

variable (ends O) in
/-- The number of rounds of growth by half-edges until nothing changes. -/
noncomputable def rounds (z : E → F2) (ε : Finset E) : ℕ :=
  sInf {t | grow ends O (relBd ends O z) (halves ends O (relBd ends O z) ε t) =
    halves ends O (relBd ends O z) ε t}

omit [DecidableEq V] [DecidablePred O] in
/-- While the growth continues, some cluster is active. -/
theorem exists_isActive_of_grow_ne {σ : V → F2} {ε : Finset E} {t : ℕ}
    (h : grow ends O σ (halves ends O σ ε t) ≠ halves ends O σ ε t) :
    ∃ v, IsActive O σ (cluster ends (grownAt ends O σ ε t) v) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, IsOdd ends O (halves ends O σ ε t) σ p := by
    by_contra hno
    push Not at hno
    exact h (grow_eq_of_forall_not_isOdd hno)
  obtain ⟨v, hv⟩ : ∃ v, (halfGraph ends (halves ends O σ ε t)).Reachable p (.inl v) := by
    by_contra hne
    push Not at hne
    have := hp.2
    rw [Finset.filter_false_of_mem (fun v _ => hne v), Finset.sum_empty] at this
    exact zero_ne_one this
  refine ⟨v, ?_⟩
  unfold grownAt
  exact isOdd_inl_iff.1 (isOdd_congr hv hp)

/-- If the growth takes more than `t` rounds, there is a connected set of more than `t / 3`
edges, at least a quarter of them faults. -/
theorem exists_witness_of_lt_rounds {z : E → F2} {ε : Finset E} {t : ℕ}
    (h : t < rounds ends O z ε) :
    ∃ T : Finset E, t / 3 + 1 ≤ #T ∧ (edgeGraph ends O).IsConnectedFinset T ∧
      #T ≤ 4 * #(T ∩ faults z ε) := by
  obtain ⟨v, hv⟩ := exists_isActive_of_grow_ne (fun h' => Nat.notMem_of_lt_sInf h h')
  obtain ⟨T, hconn, h1, h2⟩ := exists_witness_of_active hv
  have h3 := card_le_card (inter_subset_left (s₁ := T) (s₂ := faults z ε))
  exact ⟨T, by omega, hconn, h1⟩

variable [DecidableRel (edgeGraph ends O).Adj]

open Classical in
/-- **Exponential suppression for the union-find decoder.** Let every edge be adjacent to at most
`Δ` others through vertices that are not open, and every relative cycle of weight less than
`d ≥ 2` be a stabilizer. Under local stochastic faults (erasures and errors together) of rate
`p ≤ q^8` with `r = 2eΔq < 1`, the union-find decoder fails with probability at most
`|E|/(eΔ) · r^d / (1 - r)`. -/
theorem prob_uf_fail_le {S : Submodule F2 (E → F2)} {d Δ : ℕ} (hd2 : 2 ≤ d)
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    {w : Finset E → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ 8) (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1) :
    ∑ Φ with Fails ends O S Φ, w Φ ≤
      (Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ) * q) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ)
    ((edgeGraph ends O).prob_exists_fracFaulty_connected_le (M := 8) (by norm_num) hΔ hΔ1
      (le_trans (by norm_num) hd2) h hp0 hq0 hq1 hpq hr)
  obtain ⟨z, ε, hsub, F₀, σ', C₀, hF₀, hs₀, hrun, hfail⟩ := (mem_filter.1 hΦ).2
  obtain ⟨T, hconn, hdT, hT⟩ := exists_witness_of_fail hd2 hd hF₀ hs₀ hrun hfail
  exact mem_filter.2 ⟨mem_univ _, T, hdT, hconn,
    hT.trans (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter_left hsub)))⟩

open Classical in
/-- **The growth stops after `O(log n)` rounds.** Under local stochastic faults of rate
`p ≤ q^4` with `r = 2eΔq < 1`, the probability that for some error and erasure inside the fault
set the growth takes more than `t` rounds is at most `|E|/(eΔ) · r^(t/3 + 1) / (1 - r)`. -/
theorem prob_uf_rounds_le {Δ : ℕ} (hΔ : ∀ e, #((edgeGraph ends O).neighborFinset e) ≤ Δ)
    (hΔ1 : 1 ≤ Δ) {w : Finset E → ℝ} {p q : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p ≤ q ^ 4)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1) (t : ℕ) :
    ∑ Φ with ∃ z ε, faults z ε ⊆ Φ ∧ t < rounds ends O z ε, w Φ ≤
      (Fintype.card E : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * q) ^ (t / 3 + 1) / (1 - 2 * Real.exp 1 * (Δ : ℝ) * q) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ)
    ((edgeGraph ends O).prob_exists_fracFaulty_connected_le (M := 4) (by norm_num) hΔ hΔ1
      (Nat.succ_le_succ (Nat.zero_le _)) h hp0 hq0 hq1 hpq hr)
  obtain ⟨z, ε, hsub, ht⟩ := (mem_filter.1 hΦ).2
  obtain ⟨T, hcard, hconn, hT⟩ := exists_witness_of_lt_rounds ht
  exact mem_filter.2 ⟨mem_univ _, T, hcard, hconn,
    hT.trans (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter_left hsub)))⟩

end Probability

end UnionFind
