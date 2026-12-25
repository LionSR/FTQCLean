/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.ClusterParity

/-!
# The union-find decoder: cluster growth by half-edges

Algorithm 1 of Delfosse–Nickerson (arXiv:1709.06218v3, Section 2), the naive version of the
union-find decoder. Input: an erasure `ε` and a syndrome `σ`. A *cluster* is a connected
component of the erased edges, where an edge may be erased only halfway; a cluster is *odd* if
it carries an odd number of syndrome vertices. While some cluster is odd, every odd cluster grows
by one half-edge (in every direction), and clusters that meet are fused. The edges grown
completely are then added to the erasure, and the peeling decoder is applied to the grown
erasure.

## The model

Each edge `e` has two halves, `(e, false)` at `(ends e).1` and `(e, true)` at `(ends e).2`. The
grown half-edges `H` are the links of the *subdivided graph* `halfGraph ends H`, whose nodes are
the vertices (`Sum.inl v`) and the midpoints of edges (`Sum.inr e`); a half-edge joins its vertex
to its midpoint. A cluster is a connected component of this graph. A cluster is *odd*
(`IsOdd`) if it contains no open vertex and an odd number of vertices of `σ`. Clusters meeting an
open vertex do not grow: a syndrome can always be matched to an open vertex of its own cluster
(`Peeling.realisable_of_components`). With no open vertex this is the source's rule.

One round (`grow`) adds every half-edge incident to a node of an odd cluster: from a vertex all
its half-edges, from a midpoint the other half of its edge ("increasing its radius by one
half-edge"). Fusion is automatic, clusters being components. Rounds are iterated
`2 · |E|` times (`finalHalves`), after which nothing changes (`grow_finalHalves`); the grown
erasure `ufErasure` consists of the edges with both halves grown.

## Main results

* `exists_new_of_isOdd`: an odd cluster always has a half-edge to grow when the syndrome is the
  syndrome of some error; so the growth stops only when no cluster is odd
  (`not_isOdd_finalHalves`).
* `reachable_iff`: the vertices of a cluster are a connected component of the completely grown
  edges.
* `realisable_ufErasure`: at the end, the syndrome is the syndrome of a vector supported in the
  grown erasure, which contains `ε` (`subset_ufErasure`).
* `uf_consistent`: **the output of the union-find decoder is a correction with the measured
  syndrome, supported in the grown erasure**: every complete run of the peeling loop on a
  spanning relative forest of the grown erasure returns such a correction.
* `uf_corrects_erasure`: Theorem 1 of Delfosse–Nickerson for `s = 0`: an error inside an
  erasure of `t < d` edges is corrected (no cluster is odd, the grown erasure is `ε`, and the
  residual is a relative cycle of weight at most `t`). Here `d` is given by its meaning: every
  relative cycle of weight below `d` is a stabilizer.

The full Theorem 1 (`t + 2s < d`) is `UnionFind.uf_corrects` in
`FTQCLean/Binary/UnionFindDistance.lean`; the printed proof has a gap, recorded in
`docs/paper-gaps/dn_cluster_diameter.tex`. The almost-linear running time
(Algorithm 2, Union–Find data structure) is not formalized.

Source: N. Delfosse and N. H. Nickerson, *Almost-linear time decoding algorithm for topological
codes*, arXiv:1709.06218v3 (Quantum 5, 595 (2021)), Algorithm 1, Theorem 1.
-/

open Finset Peeling

namespace UnionFind

variable {V E : Type*} [Fintype E] [DecidableEq E]
variable (ends : E → V × V) (O : V → Prop)

/-- The vertex of a half-edge. -/
def endOf (h : E × Bool) : V := if h.2 then (ends h.1).2 else (ends h.1).1

/-- The **subdivided graph** whose links are the half-edges of `H`: the half-edge `h` joins the
vertex `endOf h` to the midpoint of its edge. -/
def halfGraph (H : Finset (E × Bool)) : SimpleGraph (V ⊕ E) where
  Adj p q := ∃ h ∈ H, (p = .inl (endOf ends h) ∧ q = .inr h.1) ∨
    (q = .inl (endOf ends h) ∧ p = .inr h.1)
  symm := ⟨fun _ _ ⟨h, hH, hpq⟩ => ⟨h, hH, hpq.symm⟩⟩
  loopless := ⟨fun p ⟨h, _, hpq⟩ => by
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h2 <;> cases h2⟩

open Classical in
/-- The cluster of the node `p` is **odd**: it contains no open vertex and an odd number of
vertices of `σ`. -/
def IsOdd (H : Finset (E × Bool)) (σ : V → F2) [Fintype V] (p : V ⊕ E) : Prop :=
  (∀ v, (halfGraph ends H).Reachable p (.inl v) → ¬ O v) ∧
  ∑ v ∈ univ.filter (fun v => (halfGraph ends H).Reachable p (.inl v)), σ v = 1

open Classical in
/-- **One round of growth** (steps 3–6 of Algorithm 1): every half-edge incident to a node of an
odd cluster is grown. -/
noncomputable def grow [Fintype V] (σ : V → F2) (H : Finset (E × Bool)) : Finset (E × Bool) :=
  H ∪ univ.filter fun h => ∃ p, IsOdd ends O H σ p ∧
    ((halfGraph ends H).Reachable p (.inl (endOf ends h)) ∨
      (halfGraph ends H).Reachable p (.inr h.1))

/-- The initial half-edges: both halves of every erased edge. -/
def initHalves (ε : Finset E) : Finset (E × Bool) := ε ×ˢ univ

/-- The half-edges after `2 · |E|` rounds of growth. -/
noncomputable def finalHalves [Fintype V] (σ : V → F2) (ε : Finset E) : Finset (E × Bool) :=
  (grow ends O σ)^[Fintype.card (E × Bool)] (initHalves ε)

/-- The edges whose two halves are grown. -/
def grownEdges (H : Finset (E × Bool)) : Finset E :=
  univ.filter fun e => (e, false) ∈ H ∧ (e, true) ∈ H

/-- The **grown erasure** of Algorithm 1 (step 7): the erased edges and the edges grown
completely. -/
noncomputable def ufErasure [Fintype V] (σ : V → F2) (ε : Finset E) : Finset E :=
  grownEdges (finalHalves ends O σ ε)

variable {ends O}

theorem subset_grow [Fintype V] (σ : V → F2) (H : Finset (E × Bool)) :
    H ⊆ grow ends O σ H :=
  Finset.subset_union_left

/-- If no cluster is odd, a round changes nothing. -/
theorem grow_eq_of_forall_not_isOdd [Fintype V] {σ : V → F2} {H : Finset (E × Bool)}
    (h : ∀ p, ¬ IsOdd ends O H σ p) : grow ends O σ H = H := by
  classical
  unfold grow
  convert Finset.union_empty H
  ext x
  simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_exists, not_and]
  exact fun p hp => absurd hp (h p)

/-! ### Iterating an inflationary map reaches a fixed point -/

theorem iterate_fixed {α : Type*} [Fintype α] (f : Finset α → Finset α)
    (hf : ∀ s, s ⊆ f s) (s : Finset α) :
    f (f^[Fintype.card α] s) = f^[Fintype.card α] s := by
  classical
  have key : ∀ n, f (f^[n] s) = f^[n] s ∨ n ≤ #(f^[n] s) := by
    intro n
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · left; rw [h, h]
      · by_cases hfix : f (f (f^[n] s)) = f (f^[n] s)
        · exact Or.inl hfix
        · right
          by_cases heq : f (f^[n] s) = f^[n] s
          · exact absurd (by rw [heq, heq]) hfix
          · have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hf _, Ne.symm heq⟩)
            omega
  rcases key (Fintype.card α) with h | h
  · exact h
  · have huniv : f^[Fintype.card α] s = univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) h)
    rw [huniv]
    exact Finset.eq_univ_of_forall fun x => hf _ (Finset.mem_univ x)

theorem grow_finalHalves [Fintype V] (σ : V → F2) (ε : Finset E) :
    grow ends O σ (finalHalves ends O σ ε) = finalHalves ends O σ ε :=
  iterate_fixed _ (subset_grow σ) _

theorem initHalves_subset_finalHalves [Fintype V] (σ : V → F2) (ε : Finset E) :
    initHalves ε ⊆ finalHalves ends O σ ε := by
  unfold finalHalves
  generalize Fintype.card (E × Bool) = n
  induction n with
  | zero => exact subset_refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_grow σ _)

theorem subset_ufErasure [Fintype V] (σ : V → F2) (ε : Finset E) : ε ⊆ ufErasure ends O σ ε := by
  intro e he
  have h := initHalves_subset_finalHalves (ends := ends) (O := O) σ ε
  simp only [ufErasure, grownEdges, mem_filter, mem_univ, true_and]
  exact ⟨h (Finset.mem_product.2 ⟨he, mem_univ _⟩), h (Finset.mem_product.2 ⟨he, mem_univ _⟩)⟩

omit [Fintype E] [DecidableEq E] in
theorem endOf_false (e : E) : endOf ends (e, false) = (ends e).1 := rfl
omit [Fintype E] [DecidableEq E] in
theorem endOf_true (e : E) : endOf ends (e, true) = (ends e).2 := rfl

omit [Fintype E] [DecidableEq E] in
theorem adj_of_mem {H : Finset (E × Bool)} {h : E × Bool} (hh : h ∈ H) :
    (halfGraph ends H).Adj (.inl (endOf ends h)) (.inr h.1) :=
  ⟨h, hh, Or.inl ⟨rfl, rfl⟩⟩

/-! ### Odd clusters can grow -/

section Growth

variable [Fintype V] [DecidableEq V] [DecidablePred O]

/-- **An odd cluster always has room to grow** when the syndrome is the syndrome of an error:
if a round adds no half-edge, no cluster is odd. (Otherwise the vertices of an odd cluster would
be closed under the edges of the graph, and the syndrome of any error has even weight on such a
set of vertices without open vertices.) -/
theorem not_isOdd_of_grow_eq {σ : V → F2} {z : E → F2} (hσ : relBd ends O z = σ)
    {H : Finset (E × Bool)} (hfix : grow ends O σ H = H) (p : V ⊕ E) :
    ¬ IsOdd ends O H σ p := by
  classical
  intro hodd
  set G := halfGraph ends H
  set W := univ.filter fun v => G.Reachable p (.inl v)
  have hgrown : ∀ h : E × Bool, (G.Reachable p (.inl (endOf ends h)) ∨
      G.Reachable p (.inr h.1)) → h ∈ H := by
    intro h hr
    rw [← hfix]
    exact Finset.mem_union_right _ (mem_filter.2 ⟨mem_univ _, p, hodd, hr⟩)
  -- the vertices of the cluster are closed under edges
  have hclosed : ∀ (e : E) (b : Bool), endOf ends (e, b) ∈ W → endOf ends (e, !b) ∈ W := by
    intro e b hb
    have hrb : G.Reachable p (.inl (endOf ends (e, b))) := (mem_filter.1 hb).2
    have h1 : (e, b) ∈ H := hgrown _ (Or.inl hrb)
    have hm : G.Reachable p (.inr e) := hrb.trans (adj_of_mem h1).reachable
    have h2 : (e, !b) ∈ H := hgrown _ (Or.inr hm)
    exact mem_filter.2 ⟨mem_univ _, hm.trans (adj_of_mem h2).symm.reachable⟩
  have hiff : ∀ e : E, (ends e).1 ∈ W ↔ (ends e).2 ∈ W := fun e =>
    ⟨fun h => hclosed e false h, fun h => hclosed e true h⟩
  have hsum : ∑ v ∈ W, σ v = 0 := by
    rw [← hσ]
    have h1 : ∀ v ∈ W, relBd ends O z v = bd ends z v := fun v hv => by
      rw [relBd_eq_ite]; simp [hodd.1 v (mem_filter.1 hv).2]
    rw [Finset.sum_congr rfl h1]
    simp only [bd_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [← Finset.mul_sum, sum_mark]
    by_cases h : (ends e).2 ∈ W
    · simp [(hiff e).2 h, h, F2.add_self]
    · simp [mt (hiff e).1 h, h]
  have h1 := hodd.2
  change ∑ v ∈ W, σ v = 1 at h1
  rw [hsum] at h1
  exact zero_ne_one h1

/-- **When the growth stops, no cluster is odd** (the stopping rule of Algorithm 1). -/
theorem not_isOdd_finalHalves {σ : V → F2} {z : E → F2} (hσ : relBd ends O z = σ)
    (ε : Finset E) (p : V ⊕ E) : ¬ IsOdd ends O (finalHalves ends O σ ε) σ p :=
  not_isOdd_of_grow_eq hσ (grow_finalHalves σ ε) p

end Growth

/-! ### Clusters and components of the grown edges -/

section Components

theorem reachable_of_mem_grownEdges {H : Finset (E × Bool)} {e : E} (he : e ∈ grownEdges H) :
    (LabelledCycles.graph ends (grownEdges H)).Reachable (ends e).1 (ends e).2 := by
  by_cases hne : (ends e).1 = (ends e).2
  · rw [hne]
  · exact (show (LabelledCycles.graph ends (grownEdges H)).Adj (ends e).1 (ends e).2 from
      ⟨hne, e, he, rfl⟩).reachable

variable (ends) in
/-- The vertices represented by a node: a vertex itself, or the grown ends of an edge. -/
def Rep (H : Finset (E × Bool)) : V ⊕ E → V → Prop
  | .inl x, a => a = x
  | .inr e, a => ∃ b, (e, b) ∈ H ∧ endOf ends (e, b) = a

theorem rep_reachable {H : Finset (E × Bool)} (p : V ⊕ E) {a b : V} (ha : Rep ends H p a)
    (hb : Rep ends H p b) : (LabelledCycles.graph ends (grownEdges H)).Reachable a b := by
  cases p with
  | inl x => subst ha; subst hb; rfl
  | inr e =>
    obtain ⟨b1, h1, rfl⟩ := ha
    obtain ⟨b2, h2, rfl⟩ := hb
    by_cases hb12 : b1 = b2
    · rw [hb12]
    · have he : e ∈ grownEdges H := by
        simp only [grownEdges, mem_filter, mem_univ, true_and]
        cases b1 <;> cases b2 <;> simp_all
      have := reachable_of_mem_grownEdges (ends := ends) he
      cases b1 <;> cases b2 <;> first | exact absurd rfl hb12 | exact this | exact this.symm

theorem adj_rep {H : Finset (E × Bool)} {p q : V ⊕ E} (hpq : (halfGraph ends H).Adj p q) :
    (∃ a, Rep ends H q a) ∧
      ∀ a b, Rep ends H p a → Rep ends H q b →
        (LabelledCycles.graph ends (grownEdges H)).Reachable a b := by
  obtain ⟨h, hh, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hpq
  · refine ⟨⟨endOf ends h, h.2, hh, rfl⟩, fun a b ha hb => ?_⟩
    change a = endOf ends h at ha
    subst ha
    exact rep_reachable (.inr h.1) ⟨h.2, hh, rfl⟩ hb
  · refine ⟨⟨endOf ends h, rfl⟩, fun a b ha hb => ?_⟩
    change b = endOf ends h at hb
    subst hb
    exact rep_reachable (.inr h.1) ha ⟨h.2, hh, rfl⟩

theorem reachable_of_walk {H : Finset (E × Bool)} {p q : V ⊕ E}
    (w : (halfGraph ends H).Walk p q) {a b : V} (ha : Rep ends H p a) (hb : Rep ends H q b) :
    (LabelledCycles.graph ends (grownEdges H)).Reachable a b := by
  induction w generalizing a with
  | nil => exact rep_reachable _ ha hb
  | cons hadj w ih =>
    obtain ⟨⟨a', ha'⟩, hrep⟩ := adj_rep hadj
    exact (hrep a a' ha ha').trans (ih ha' hb)

/-- **The vertices of a cluster are a connected component of the grown edges**: two vertices
are in the same cluster of the subdivided graph iff they are joined by completely grown
edges. -/
theorem reachable_iff {H : Finset (E × Bool)} {u w : V} :
    (halfGraph ends H).Reachable (.inl u) (.inl w) ↔
      (LabelledCycles.graph ends (grownEdges H)).Reachable u w := by
  constructor
  · rintro ⟨p⟩
    exact reachable_of_walk p rfl rfl
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | @cons a b c hadj p ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      obtain ⟨-, e, he, hfp⟩ := hadj
      simp only [grownEdges, mem_filter, mem_univ, true_and] at he
      have h12 : (halfGraph ends H).Reachable (.inl (ends e).1) (.inl (ends e).2) :=
        (adj_of_mem (ends := ends) he.1).reachable.trans
          (adj_of_mem (ends := ends) he.2).symm.reachable
      unfold LabelledCycles.footprint at hfp
      rcases Sym2.eq_iff.1 hfp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact h12
      · rw [← h1, ← h2]; exact h12.symm

end Components

/-! ### The output of the decoder -/

section Output

variable [Fintype V] [DecidableEq V] [DecidablePred O]

/-- **At the end of the growth the syndrome is realised inside the grown erasure.** -/
theorem realisable_ufErasure {z : E → F2} (ε : Finset E) :
    ∃ c ∈ supp (ufErasure ends O (relBd ends O z) ε),
      relBd ends O c = relBd ends O z := by
  classical
  set σ := relBd ends O z
  set H := finalHalves ends O σ ε
  refine realisable_of_components _ σ (fun v hv => relBd_apply_of_open ends O z hv)
    fun u hu => ?_
  have hu' : ∀ w, (halfGraph ends H).Reachable (.inl u) (.inl w) → ¬ O w :=
    fun w hw => hu w (reachable_iff.1 hw)
  have hnot := not_isOdd_finalHalves (ends := ends) (O := O) (rfl : relBd ends O z = σ) ε (.inl u)
  have hfilter : univ.filter (fun w => (halfGraph ends H).Reachable (.inl u) (.inl w)) =
      univ.filter ((LabelledCycles.graph ends (ufErasure ends O σ ε)).Reachable u) := by
    ext w; simp only [mem_filter, mem_univ, true_and]; exact reachable_iff
  have : ¬ ∑ w ∈ univ.filter (fun w => (halfGraph ends H).Reachable (.inl u) (.inl w)),
      σ w = 1 := fun h => hnot ⟨hu', h⟩
  rw [hfilter] at this
  rcases F2.eq_zero_or_eq_one (∑ w ∈ univ.filter
    ((LabelledCycles.graph ends (ufErasure ends O σ ε)).Reachable u), σ w) with h | h
  · exact h
  · exact absurd h this

/-- **The union-find decoder returns a correction consistent with the syndrome** (Algorithm 1,
step 8). Let `F` be a spanning relative forest of the grown erasure. Every complete run of the
peeling loop on `F` from the syndrome of the error `z` ends with the empty syndrome and returns
a correction supported in the grown erasure with the syndrome of `z`; one exists. -/
theorem uf_consistent {z : E → F2} {ε F : Finset E} (hF : IsForest ends O F)
    (hs : Spans ends O (ufErasure ends O (relBd ends O z) ε) F) :
    (∃ σ' C, Run ends O (F, relBd ends O z, 0) (∅, σ', C)) ∧
    ∀ σ' C, Run ends O (F, relBd ends O z, 0) (∅, σ', C) →
      σ' = 0 ∧ C ∈ supp (ufErasure ends O (relBd ends O z) ε) ∧
        relBd ends O C = relBd ends O z := by
  obtain ⟨c, hc, hcσ⟩ := realisable_ufErasure (ends := ends) (O := O) (z := z) ε
  have h := peeling_decoder hF hs hc
  rw [hcσ] at h
  exact ⟨h.1, h.2.1⟩

/-- **Reduction of Theorem 1 to the geometry of the grown erasure.** If every relative cycle
supported in the grown erasure together with the support of the error lies in `S`, the
union-find decoder corrects the error: the residual `z + C` lies in `S`. -/
theorem uf_corrects_of {z : E → F2} {ε F : Finset E} {S : Submodule F2 (E → F2)}
    (hF : IsForest ends O F) (hs : Spans ends O (ufErasure ends O (relBd ends O z) ε) F)
    (hgeo : ∀ w ∈ supp (ufErasure ends O (relBd ends O z) ε ∪ univ.filter (z · ≠ 0)),
      relBd ends O w = 0 → w ∈ S)
    {σ' : V → F2} {C : E → F2} (hrun : Run ends O (F, relBd ends O z, 0) (∅, σ', C)) :
    z + C ∈ S := by
  obtain ⟨-, hC, hCσ⟩ := (uf_consistent hF hs).2 σ' C hrun
  refine hgeo _ (fun e he => ?_) ?_
  · simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at he
    simp [he.2, hC e he.1]
  · rw [map_add, hCσ, ← two_smul F2, show (2 : F2) = 0 from rfl, zero_smul]

/-- **Theorem 1 of Delfosse–Nickerson for `s = 0`: erasures of fewer than `d` qubits are
corrected.** Here `d` is given by its meaning: every relative cycle of weight less than `d` lies
in the stabilizer space `S`. If the error `z` is supported in the erasure `ε` and `|ε| < d`, no
cluster is odd, the grown erasure is `ε`, and the union-find decoder corrects `z`. -/
theorem uf_corrects_erasure {z : E → F2} {ε F : Finset E} {S : Submodule F2 (E → F2)} {d : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → #(univ.filter (w · ≠ 0)) < d → w ∈ S)
    (hz : z ∈ supp ε) (ht : ε.card < d)
    (hF : IsForest ends O F) (hs : Spans ends O (ufErasure ends O (relBd ends O z) ε) F)
    {σ' : V → F2} {C : E → F2} (hrun : Run ends O (F, relBd ends O z, 0) (∅, σ', C)) :
    z + C ∈ S := by
  classical
  set σ := relBd ends O z
  -- no initial cluster is odd
  have hno : ∀ p, ¬ IsOdd ends O (initHalves ε) σ p := by
    intro p hodd
    have hpos := hodd.2
    obtain ⟨u, hu⟩ : ∃ u, (halfGraph ends (initHalves ε)).Reachable p (.inl u) := by
      by_contra h
      push Not at h
      rw [Finset.filter_false_of_mem (fun v _ => h v), Finset.sum_empty] at hpos
      exact zero_ne_one hpos
    have hge : grownEdges (initHalves ε) = ε := by
      ext e; simp [grownEdges, initHalves]
    have hfilter : univ.filter (fun v => (halfGraph ends (initHalves ε)).Reachable p (.inl v)) =
        univ.filter ((LabelledCycles.graph ends ε).Reachable u) := by
      ext w
      simp only [mem_filter, mem_univ, true_and]
      have hr := reachable_iff (ends := ends) (H := initHalves ε) (u := u) (w := w)
      rw [hge] at hr
      rw [← hr]
      exact ⟨fun h => hu.symm.trans h, fun h => hu.trans h⟩
    rw [hfilter] at hpos
    have h0 := components_of_realisable (O := O) hz u (fun w hw => by
      have hr := reachable_iff (ends := ends) (H := initHalves ε) (u := u) (w := w)
      rw [hge] at hr
      exact hodd.1 w (hu.trans (hr.2 hw)))
    exact zero_ne_one (h0.symm.trans hpos)
  have hfin : finalHalves ends O σ ε = initHalves ε := by
    unfold finalHalves
    generalize Fintype.card (E × Bool) = n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      exact grow_eq_of_forall_not_isOdd hno
  have hU : ufErasure ends O σ ε = ε := by
    ext e; simp [ufErasure, hfin, grownEdges, initHalves]
  refine uf_corrects_of hF hs (fun w hw hw0 => hd w hw0 (lt_of_le_of_lt ?_ ht)) hrun
  rw [hU] at hw
  refine Finset.card_le_card fun e he => ?_
  have hwe : w e ≠ 0 := (mem_filter.1 he).2
  by_contra heε
  refine hwe (hw e ?_)
  simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not]
  exact ⟨heε, hz e heε⟩

end Output

end UnionFind
