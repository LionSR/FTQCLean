/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.Matching.WeightedMatching
import FTQCLean.FT.Decoding.UnionFind.ExpectedRounds

/-!
# The union-find decoder of a detector error model

Let every fault of a detector error model flip the detectors at the ends of one link of a matching
graph (`MatchingGraph`). The union-find decoder of the model runs on this graph: its edges are the
links, its open vertices are the virtual boundary vertices, and the syndrome of a vertex is the
value of the detector there. The decoder grows clusters by half-edges, peels a spanning forest of
the grown edges, and returns faults whose links are the correction.

The faults need not be independent. For local stochastic noise the set of links that occur is again
local stochastic, and the rate of a link is the sum of the rates of its faults
(`IsLocalStochastic.pushWeight`). So the general theorems of
`FTQCLean/FT/Decoding/UnionFind/Tail.lean` apply.

## Main definitions

* `MatchingGraph.Vertex`, `MatchingGraph.Edge`, `MatchingGraph.ends`, `MatchingGraph.IsOpen`: the
  matching graph as input of the union-find decoder.
* `MatchingGraph.IsUnionFind ε dec`: the decoder `dec` returns, on every syndrome, the output of
  some run of the union-find decoder with the erasure `ε`; any spanning forest and any order of
  peeling is allowed.
* `MatchingGraph.growthRounds ε f`: the number of rounds of growth for the error `f` and the
  erasure `ε`.

## Main statements

* `MatchingGraph.exists_isUnionFind`: such decoders exist.
* `MatchingGraph.IsUnionFind.isConsistent`: they return a correction with the measured syndrome.
* `MatchingGraph.prob_unionFind_fail_le`: exponential suppression of the logical error, for errors
  mixed with heralded erasures.
* `MatchingGraph.prob_unionFind_fail_errors_le`: the exponent `d / 2`, for errors without erasures.
* `MatchingGraph.prob_growthRounds_le`, `MatchingGraph.expected_growthRounds_le`: the number of
  rounds of growth is `O(log n)`, in probability and in expectation.

Source of the decoder: N. Delfosse and N. H. Nickerson, arXiv:1709.06218v3, Algorithm 1. Source of
the detector graph: Yoshida, Lake and Yamasaki, arXiv:2602.20238, Definition 2.
-/

open Finset Matrix Peeling

namespace MatchingGraph

variable {Con Obs ι V : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq V]
  {P : DistProblem Con Obs ι} (G : MatchingGraph P V)

/-! ### The graph of the decoder -/

/-- The links of the matching graph. -/
def links : Finset (Sym2 V) := univ.biUnion fun μ => (G.lab μ).toFinset

/-- The vertices of the matching graph: the positions of the detectors and the ends of the links. -/
def vertices : Finset V := univ.image G.pos ∪ G.links.biUnion Sym2.toFinset

/-- The links as a type: the edges on which the union-find decoder runs. -/
abbrev Edge : Type _ := G.links

/-- The vertices as a type. -/
abbrev Vertex : Type _ := G.vertices

variable {G}

theorem mem_links {e : Sym2 V} : e ∈ G.links ↔ ∃ μ, G.lab μ = some e := by
  simp [links]

theorem mem_vertices_of_mem {e : Sym2 V} (he : e ∈ G.links) {v : V} (hv : v ∈ e) :
    v ∈ G.vertices :=
  mem_union_right _ (mem_biUnion.2 ⟨e, he, Sym2.mem_toFinset.2 hv⟩)

theorem pos_mem_vertices (d : Con) : G.pos d ∈ G.vertices :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ d))

variable (G)

/-- The ends of a link, in some order. -/
noncomputable def ends (e : G.Edge) : G.Vertex × G.Vertex :=
  (⟨(Quot.out e.val).1, mem_vertices_of_mem e.property (Sym2.out_fst_mem _)⟩,
    ⟨(Quot.out e.val).2, mem_vertices_of_mem e.property (Sym2.out_snd_mem _)⟩)

/-- The open vertices: the virtual vertices of the two boundaries. -/
def IsOpen (v : G.Vertex) : Prop := v.val ∈ G.A ∪ G.B

noncomputable instance : DecidablePred G.IsOpen := Classical.decPred _

noncomputable instance : DecidableRel (UnionFind.edgeGraph G.ends G.IsOpen).Adj :=
  Classical.decRel _

theorem mk_ends (e : G.Edge) : s((G.ends e).1.val, (G.ends e).2.val) = e.val := Quot.out_eq e.val

theorem mem_iff_ends (e : G.Edge) (v : G.Vertex) :
    v.val ∈ e.val ↔ (G.ends e).1 = v ∨ (G.ends e).2 = v := by
  rw [← G.mk_ends e, Sym2.mem_iff, Subtype.ext_iff, Subtype.ext_iff, eq_comm, @eq_comm _ v.val]

/-- The link of a fault as an edge of the graph. -/
def edgeLab (μ : ι) : Option G.Edge :=
  if h : (G.lab μ).isSome then
    some ⟨(G.lab μ).get h, mem_links.2 ⟨μ, (Option.some_get _).symm⟩⟩
  else none

theorem edgeLab_eq_some {μ : ι} {e : G.Edge} : G.edgeLab μ = some e ↔ G.lab μ = some e.val := by
  unfold edgeLab
  split_ifs with h
  · rw [Option.some.injEq, Subtype.ext_iff]
    exact ⟨fun h' => h' ▸ (Option.some_get h).symm, fun h' => by simp [h']⟩
  · simp only [false_iff]
    exact fun h' => h (h' ▸ rfl)

/-- The faults of `x` on every link, modulo two. -/
def linkVec (x : ι → F2) (e : G.Edge) : F2 := ∑ μ with G.edgeLab μ = some e, x μ

theorem linkVec_add (x y : ι → F2) : G.linkVec (x + y) = G.linkVec x + G.linkVec y := by
  funext e; simp [linkVec, sum_add_distrib]

/-- Sums over faults of functions of the link are sums over the links. -/
theorem sum_elim_mul (g : Sym2 V → F2) (x : ι → F2) :
    ∑ μ, (G.lab μ).elim 0 g * x μ = ∑ e : G.Edge, g e.val * G.linkVec x e := by
  simp only [linkVec, mul_sum]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun μ _ => ?_
  cases h : G.edgeLab μ with
  | none =>
    have : G.lab μ = none := by
      by_contra hne
      obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hne
      have := G.edgeLab_eq_some.2
        (show G.lab μ = some (⟨e, mem_links.2 ⟨μ, he⟩⟩ : G.Edge).val from he)
      rw [h] at this
      cases this
    simp [this]
  | some e =>
    rw [G.edgeLab_eq_some.1 h]
    simp

theorem mark_ends (e : G.Edge) (v : G.Vertex) :
    EndpointPairing.mark (G.ends e).1 (G.ends e).2 v = e.val.incidence {v.val} := by
  classical
  conv_rhs => rw [← G.mk_ends e]
  rw [Sym2.incidence_mk]
  simp only [EndpointPairing.mark, Pi.add_apply, Pi.single_apply, Set.mem_singleton_iff,
    Subtype.ext_iff, eq_comm]

/-- The syndrome of a vertex: the value of the detector there, and `0` at an open vertex. -/
noncomputable def vertexSyndrome (σ : Con → F2) (v : G.Vertex) : F2 :=
  open Classical in if h : ∃ d, G.pos d = v.val then σ h.choose else 0

/-- **The syndrome of an error is the relative boundary of its links.** -/
theorem relBd_linkVec (x : ι → F2) :
    relBd G.ends G.IsOpen (G.linkVec x) = G.vertexSyndrome (P.H *ᵥ x) := by
  funext v
  rw [relBd_apply]
  unfold vertexSyndrome
  split_ifs with ho hd hd
  · obtain ⟨d, hd⟩ := hd
    exact (G.pos_notMem d (hd ▸ ho)).elim
  · rfl
  · have hv := hd.choose_spec
    simp only [mulVec, dotProduct, G.H_eq]
    rw [G.sum_elim_mul, hv]
    exact sum_congr rfl fun e _ => by rw [G.mark_ends, mul_comm]
  · refine sum_eq_zero fun e _ => ?_
    rw [G.mark_ends, Sym2.incidence_eq_zero_of_forall_notMem, mul_zero]
    rintro u hu rfl
    obtain ⟨μ, hμ⟩ := mem_links.1 e.property
    exact hd (G.interior μ e.val hμ _ hu (fun h => ho (Or.inl h)) fun h => ho (Or.inr h))

theorem vertexSyndrome_pos (x : ι → F2) (d : Con) :
    G.vertexSyndrome (P.H *ᵥ x) ⟨G.pos d, pos_mem_vertices d⟩ = (P.H *ᵥ x) d := by
  have h : ∃ d', G.pos d' = G.pos d := ⟨d, rfl⟩
  have h1 : G.vertexSyndrome (P.H *ᵥ x) ⟨G.pos d, pos_mem_vertices d⟩ = (P.H *ᵥ x) h.choose :=
    dite_eq_left h
  rw [h1]
  simp only [mulVec, dotProduct, G.H_eq, h.choose_spec]

/-- The space of link vectors that do not flip the observables. -/
noncomputable def trivialSpace : Submodule F2 (G.Edge → F2) where
  carrier := {w | ∑ e, e.val.incidence G.A * w e = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, mul_add, sum_add_distrib] at *
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum] at *
    rw [ha, mul_zero]

theorem mulVec_L_eq_zero {x : ι → F2} (h : G.linkVec x ∈ G.trivialSpace) : P.L *ᵥ x = 0 := by
  funext o
  simp only [mulVec, dotProduct, G.L_eq, Pi.zero_apply]
  rw [G.sum_elim_mul]
  exact h

/-! ### The decoder -/

/-- The links of a set of heralded faults. -/
def heralded (ε : Finset ι) : Finset G.Edge := labelSet G.edgeLab ε

/-- **Union-find decoders of a detector error model** (Delfosse–Nickerson, Algorithm 1), with the
heralded faults `ε` as erasure. For the syndrome of every error `f`, the correction of `dec` has the
links `C`, where `C` is the output of a complete run of the peeling loop on some spanning forest `F`
of the grown erasure. The forest and the order of peeling are free. -/
def IsUnionFind (ε : Finset ι) (dec : Decoder P) : Prop :=
  ∀ f : ι → F2, ∃ F σ', IsForest G.ends G.IsOpen F ∧
    Spans G.ends G.IsOpen (UnionFind.ufErasure G.ends G.IsOpen
      (G.vertexSyndrome (P.H *ᵥ f)) (G.heralded ε)) F ∧
    Run G.ends G.IsOpen (F, G.vertexSyndrome (P.H *ᵥ f), 0)
      (∅, σ', G.linkVec (dec.decode (P.H *ᵥ f)))

/-- Every link vector comes from a vector of faults. -/
theorem linkVec_surjective : Function.Surjective G.linkVec := by
  classical
  intro C
  choose rep hrep using fun e : G.Edge => mem_links.1 e.property
  refine ⟨fun μ => ∑ e, if rep e = μ then C e else 0, funext fun e => ?_⟩
  unfold linkVec
  rw [sum_comm]
  rw [sum_eq_single e]
  · rw [sum_ite_eq]
    simp [G.edgeLab_eq_some, hrep]
  · intro e' _ hne
    rw [sum_ite_eq]
    refine ite_eq_right fun h => hne ?_
    have h1 := (mem_filter.1 h).2
    rw [G.edgeLab_eq_some, hrep, Option.some.injEq] at h1
    exact Subtype.ext h1
  · simp

/-- **Union-find decoders exist**, for every erasure. -/
theorem exists_isUnionFind (ε : Finset ι) : ∃ dec : Decoder P, G.IsUnionFind ε dec := by
  classical
  have key : ∀ σ : Con → F2, ∃ c : ι → F2, (∃ f, P.H *ᵥ f = σ) → ∃ F σ',
      IsForest G.ends G.IsOpen F ∧ Spans G.ends G.IsOpen (UnionFind.ufErasure G.ends G.IsOpen
        (G.vertexSyndrome σ) (G.heralded ε)) F ∧
      Run G.ends G.IsOpen (F, G.vertexSyndrome σ, 0) (∅, σ', G.linkVec c) := by
    intro σ
    by_cases h : ∃ f, P.H *ᵥ f = σ
    · obtain ⟨f, rfl⟩ := h
      obtain ⟨F, hF, hs⟩ := exists_spans (ends := G.ends) (O := G.IsOpen)
        (UnionFind.ufErasure G.ends G.IsOpen (G.vertexSyndrome (P.H *ᵥ f)) (G.heralded ε))
      rw [← G.relBd_linkVec] at hs
      obtain ⟨σ', C, hrun⟩ := (UnionFind.uf_consistent hF hs).1
      obtain ⟨c, rfl⟩ := G.linkVec_surjective C
      rw [G.relBd_linkVec] at hs hrun
      exact ⟨c, fun _ => ⟨F, σ', hF, hs, hrun⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose c hc using key
  exact ⟨⟨c⟩, fun f => hc _ ⟨f, rfl⟩⟩

variable {G}

/-- **Union-find decoders return a correction with the measured syndrome.** -/
theorem IsUnionFind.isConsistent {ε : Finset ι} {dec : Decoder P} (h : G.IsUnionFind ε dec) :
    dec.IsConsistent := by
  intro f
  obtain ⟨F, σ', hF, hs, hrun⟩ := h f
  rw [← G.relBd_linkVec] at hs hrun
  have h1 := ((UnionFind.uf_consistent hF hs).2 _ _ hrun).2.2
  rw [G.relBd_linkVec, G.relBd_linkVec] at h1
  funext d
  rw [← G.vertexSyndrome_pos, ← G.vertexSyndrome_pos, h1]

theorem faults_linkVec_subset {f : ι → F2} {ε Φ : Finset ι} (hf : ∀ μ, f μ ≠ 0 → μ ∈ Φ)
    (hε : ε ⊆ Φ) : UnionFind.faults (G.linkVec f) (G.heralded ε) ⊆ labelSet G.edgeLab Φ := by
  intro e he
  rcases mem_union.1 he with he | he
  · obtain ⟨μ, hμ, h⟩ := mem_labelSet.1 he
    exact mem_labelSet.2 ⟨μ, hε hμ, h⟩
  · obtain ⟨μ, hμ, hne⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.1 he).2
    exact mem_labelSet.2 ⟨μ, hf μ hne, (mem_filter.1 hμ).2⟩

/-- A logical error of a union-find decoder is a failure in the sense of `UnionFind.Fails`. -/
theorem IsUnionFind.fails {ε : Finset ι} {dec : Decoder P} (h : G.IsUnionFind ε dec) {f : ι → F2}
    {Φ : Finset ι} (hf : ∀ μ, f μ ≠ 0 → μ ∈ Φ) (hε : ε ⊆ Φ)
    (hfail : P.L *ᵥ (f + dec.decode (P.H *ᵥ f)) ≠ 0) :
    UnionFind.Fails G.ends G.IsOpen G.trivialSpace (labelSet G.edgeLab Φ) := by
  obtain ⟨F, σ', hF, hs, hrun⟩ := h f
  rw [← G.relBd_linkVec] at hs hrun
  exact ⟨G.linkVec f, G.heralded ε, faults_linkVec_subset hf hε, F, σ', _, hF, hs, hrun,
    fun hmem => hfail (G.mulVec_L_eq_zero (G.linkVec_add _ _ ▸ hmem))⟩

/-! ### Distance and degree -/

/-- **The distance of the matching graph.** If a height function changes by at most one along every
link, is at most `0` on `A` and at least `d` on `B`, then every relative cycle with fewer than `d`
links flips no observable. -/
theorem mem_trivialSpace_of_card_lt {h : V → ℤ}
    (hh : ∀ μ u v, G.lab μ = some s(u, v) → h v ≤ h u + 1) {d : ℕ} (hA : ∀ a ∈ G.A, h a ≤ 0)
    (hB : ∀ b ∈ G.B, (d : ℤ) ≤ h b) (w : G.Edge → F2) (hw : relBd G.ends G.IsOpen w = 0)
    (hcard : #(univ.filter (w · ≠ 0)) < d) : w ∈ G.trivialSpace := by
  classical
  by_contra hne
  set R : Finset (Sym2 V) := (univ.filter (w · ≠ 0)).map (Function.Embedding.subtype _) with hR
  have hsum : ∀ S : Set V, ∑ e ∈ R, e.incidence S = ∑ e : G.Edge, e.val.incidence S * w e := by
    intro S
    rw [hR, sum_map, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    rcases F2.eq_zero_or_eq_one (w e) with h0 | h0 <;> simp [h0]
  have hlink : ∀ e ∈ R, e ∈ G.links := fun e he => by
    obtain ⟨e', -, rfl⟩ := mem_map.1 he
    exact e'.property
  have heven : ∀ v, v ∉ G.A → v ∉ G.B → ∑ e ∈ R, e.incidence {v} = 0 := by
    intro v hvA hvB
    by_cases hv : v ∈ G.vertices
    · have h1 := congrFun hw ⟨v, hv⟩
      rw [relBd_apply, ite_eq_right fun ho => ho.elim hvA hvB] at h1
      rw [hsum]
      refine (sum_congr rfl fun e _ => ?_).trans h1
      rw [G.mark_ends, mul_comm]
    · refine sum_eq_zero fun e he => Sym2.incidence_eq_zero_of_forall_notMem ?_
      rintro u hu rfl
      exact hv (mem_vertices_of_mem (hlink e he) hu)
  obtain ⟨a, ha, b, hb, p, hp, -⟩ := exists_isPath_of_relativeCycle heven
    (by rw [hsum]; exact hne)
  have hlen : ∀ {a b : V} (p : (SimpleGraph.fromEdgeSet (R : Set (Sym2 V))).Walk a b),
      h b ≤ h a + p.length := by
    intro a b p
    induction p with
    | nil => simp
    | cons hadj p ih =>
      rw [SimpleGraph.fromEdgeSet_adj] at hadj
      obtain ⟨μ, hμ⟩ := mem_links.1 (hlink _ (mem_coe.1 hadj.1))
      have := hh μ _ _ hμ
      rw [SimpleGraph.Walk.length_cons]
      push_cast
      omega
  have h1 := hlen p
  have h2 := hA a ha
  have h3 := hB b hb
  have h4 : p.length ≤ #R := by
    rw [← p.length_edges, ← List.toFinset_card_of_nodup hp.isTrail.edges_nodup]
    refine card_le_card fun e he => ?_
    have := p.edges_subset_edgeSet (List.mem_toFinset.1 he)
    rw [SimpleGraph.edgeSet_fromEdgeSet] at this
    exact mem_coe.1 this.1
  have h5 : #R = #(univ.filter (w · ≠ 0)) := card_map _
  omega

/-- **The degree of the matching graph.** If all links have one of `D` directions, at most `D` links
end at every vertex. -/
theorem card_filter_ends_le [AddCommGroup V] {steps : Finset V}
    (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps) (v : G.Vertex) :
    #(univ.filter fun e : G.Edge => (G.ends e).1 = v ∨ (G.ends e).2 = v) ≤ #steps := by
  refine (card_le_card_of_surjOn (fun x => s(v.val, v.val + x))
    (t := (univ.filter fun e : G.Edge => (G.ends e).1 = v ∨ (G.ends e).2 = v).map
      (Function.Embedding.subtype _)) ?_).trans_eq' (card_map _)
  intro e he
  obtain ⟨e, he, rfl⟩ := mem_map.1 (mem_coe.1 he)
  have hve := (G.mem_iff_ends e v).2 (by simpa using he)
  obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.1 hve
  obtain ⟨μ, hμ⟩ := mem_links.1 e.property
  refine ⟨u - v.val, mem_coe.2 (hsteps μ _ _ (hu ▸ hμ)), ?_⟩
  simp only [add_sub_cancel]
  exact hu.symm

theorem card_neighborFinset_le [AddCommGroup V] {steps : Finset V}
    (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps) (e : G.Edge) :
    #((UnionFind.edgeGraph G.ends G.IsOpen).neighborFinset e) ≤ 2 * (#steps - 1) :=
  UnionFind.card_neighborFinset_edgeGraph_le (fun v _ => card_filter_ends_le hsteps v) e

/-! ### Probabilities -/

theorem linkRate_edgeLab (q : ι → ℝ) (e : G.Edge) :
    linkRate G.edgeLab q e = linkRate G.lab q e.val := by
  unfold linkRate
  simp only [G.edgeLab_eq_some]

/-- The links that occur are local stochastic, if the faults are. -/
theorem isLocalStochastic_links [DecidableEq ι] {w : Finset ι → ℝ} {q : ι → ℝ}
    (hw : IsLocalStochastic w q)
    {p : ℝ} (hrate : ∀ e ∈ G.links, linkRate G.lab q e ≤ p) :
    IsLocalStochastic (pushWeight G.edgeLab w) (fun _ => p) :=
  (hw.pushWeight G.edgeLab).mono fun e => (linkRate_edgeLab q e).trans_le (hrate e.val e.property)

/-- **Exponential suppression for the union-find decoder of a detector error model.** Let the
links that occur be local stochastic with rate `p ≤ s^6` (`isLocalStochastic_links`), let every link
be adjacent to at most `Δ` others at detectors, and let every relative cycle that flips an
observable have at least `d ≥ 2` links. The probability that the fault set contains an error `f` and
heralded faults `ε` for which the union-find decoder leaves a logical error is at most `|links|/(eΔ)
· r^d / (1 - r)`, with `r = 2eΔs < 1`. -/
theorem prob_unionFind_fail_le {dec : ErasureDecoder P}
    (hdec : ∀ ε, G.IsUnionFind ε ⟨dec.decode ε⟩) {d Δ : ℕ} (hd2 : 2 ≤ d)
    (hd : ∀ x, relBd G.ends G.IsOpen x = 0 → #(univ.filter (x · ≠ 0)) < d → x ∈ G.trivialSpace)
    (hΔ : ∀ e, #((UnionFind.edgeGraph G.ends G.IsOpen).neighborFinset e) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    {w : Finset ι → ℝ} (hw0 : ∀ Φ, 0 ≤ w Φ) {p s : ℝ}
    (hw : IsLocalStochastic (pushWeight G.edgeLab w) (fun _ => p)) (hp0 : 0 ≤ p)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hps : p ≤ s ^ 6) (hr : 2 * Real.exp 1 * (Δ : ℝ) * s < 1) :
    eventProb w (fun Φ => ∃ f : ι → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧ ∃ ε ⊆ Φ,
        P.L *ᵥ (f + dec.decode ε (P.H *ᵥ f)) ≠ 0) ≤
      (#G.links : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ) * s) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * s) := by
  classical
  have h1 := UnionFind.prob_uf_fail_le hd2 hd hΔ hΔ1 hw hp0 hs0 hs1
    hps hr
  rw [Fintype.card_coe] at h1
  refine le_trans ?_ h1
  rw [sum_pushWeight, sum_filter_eq_eventProb]
  exact eventProb_mono hw0 fun Φ ⟨f, hf, ε, hε, hfail⟩ => (hdec ε).fails hf hε hfail

/-- **The exponent `d / 2`.** Under the hypotheses of `prob_unionFind_fail_le`, for errors without
heralded faults and `d ≥ 1`: if the links that occur are local stochastic with rate `p` and
`(8eΔ)^10 √p ≤ 1`, the probability that the fault set contains an error for which the union-find
decoder leaves a logical error is at most `|links|/(eΔ) · ((8eΔ)^10 √p)^d`. -/
theorem prob_unionFind_fail_errors_le {dec : Decoder P} (hdec : G.IsUnionFind ∅ dec) {d Δ : ℕ}
    (hd1 : 1 ≤ d)
    (hd : ∀ x, relBd G.ends G.IsOpen x = 0 → #(univ.filter (x · ≠ 0)) < d → x ∈ G.trivialSpace)
    (hΔ : ∀ e, #((UnionFind.edgeGraph G.ends G.IsOpen).neighborFinset e) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    {w : Finset ι → ℝ} (hw0 : ∀ Φ, 0 ≤ w Φ) {p : ℝ}
    (hw : IsLocalStochastic (pushWeight G.edgeLab w) (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : (8 * (Real.exp 1 * (Δ : ℝ))) ^ 10 * √p ≤ 1) :
    eventProb w (fun Φ => ∃ f : ι → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧
        P.L *ᵥ (f + dec.decode (P.H *ᵥ f)) ≠ 0) ≤
      (#G.links : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        ((8 * (Real.exp 1 * (Δ : ℝ))) ^ 10 * √p) ^ d := by
  classical
  have h1 := UnionFind.prob_uf_fail_errors_le hd1 hd hΔ hΔ1 hw hp0 hp
  rw [Fintype.card_coe] at h1
  refine le_trans ?_ h1
  rw [sum_pushWeight, sum_filter_eq_eventProb]
  refine eventProb_mono hw0 fun Φ ⟨f, hf, hfail⟩ => ?_
  obtain ⟨F, σ', hF, hs, hrun⟩ := hdec f
  have h0 : G.heralded ∅ = ∅ := by
    ext e
    simp [heralded]
  rw [← G.relBd_linkVec] at hs hrun
  rw [h0] at hs
  refine ⟨G.linkVec f, fun e he => ?_, F, σ', _, hF, hs, hrun,
    fun hmem => hfail (G.mulVec_L_eq_zero (G.linkVec_add _ _ ▸ hmem))⟩
  exact faults_linkVec_subset hf (empty_subset Φ)
    (mem_union_right _ (mem_filter.2 ⟨mem_univ _, he⟩))

variable (G) in
/-- The number of rounds of growth by half-edges until nothing changes, for the error `f` and the
heralded faults `ε`. -/
noncomputable def growthRounds (f : ι → F2) (ε : Finset ι) : ℕ :=
  UnionFind.rounds G.ends G.IsOpen (G.linkVec f) (G.heralded ε)

theorem growthRounds_le_maxRounds {f : ι → F2} {ε Φ : Finset ι} (hf : ∀ μ, f μ ≠ 0 → μ ∈ Φ)
    (hε : ε ⊆ Φ) :
    G.growthRounds f ε ≤ UnionFind.maxRounds G.ends G.IsOpen (labelSet G.edgeLab Φ) :=
  UnionFind.rounds_le_maxRounds (faults_linkVec_subset hf hε)

/-- **The growth stops after `O(log n)` rounds**: the probability that for some error and some
heralded faults inside the fault set the growth takes more than `t` rounds is at most
`|links|/(eΔ) · r^(t/2 + 1) / (1 - r)`. -/
theorem prob_growthRounds_le {Δ : ℕ}
    (hΔ : ∀ e, #((UnionFind.edgeGraph G.ends G.IsOpen).neighborFinset e) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    {w : Finset ι → ℝ} (hw0 : ∀ Φ, 0 ≤ w Φ) {p s : ℝ}
    (hw : IsLocalStochastic (pushWeight G.edgeLab w) (fun _ => p)) (hp0 : 0 ≤ p)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hps : p ≤ s ^ 3) (hr : 2 * Real.exp 1 * (Δ : ℝ) * s < 1) (t : ℕ) :
    eventProb w (fun Φ => ∃ f : ι → F2, (∀ μ, f μ ≠ 0 → μ ∈ Φ) ∧ ∃ ε ⊆ Φ,
        t < G.growthRounds f ε) ≤
      (#G.links : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (2 * Real.exp 1 * (Δ : ℝ) * s) ^ (t / 2 + 1) /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * s) := by
  classical
  have h1 := UnionFind.prob_uf_rounds_le hΔ hΔ1 hw hp0 hs0 hs1
    hps hr t
  rw [Fintype.card_coe] at h1
  refine le_trans ?_ h1
  rw [sum_pushWeight, sum_filter_eq_eventProb]
  exact eventProb_mono hw0 fun Φ ⟨f, hf, ε, hε, ht⟩ =>
    ⟨_, _, faults_linkVec_subset hf hε, ht⟩

/-- **The expected number of rounds of growth is at most `4 + 2 log₂ N`** for a graph with at most
`N` links, if every link has rate at most `(4eΔ)⁻³`. The error `f Φ` and the heralded faults `ε
Φ` may depend on the fault set `Φ` in any way. -/
theorem expected_growthRounds_le {Δ : ℕ}
    (hΔ : ∀ e, #((UnionFind.edgeGraph G.ends G.IsOpen).neighborFinset e) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    {w : Finset ι → ℝ} (hw0 : ∀ Φ, 0 ≤ w Φ) {p : ℝ}
    (hw : IsLocalStochastic (pushWeight G.edgeLab w) (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p ≤ (1 / (4 * Real.exp 1 * (Δ : ℝ))) ^ 3) {N : ℕ} (hN : 1 ≤ N) (hNl : #G.links ≤ N)
    {f : Finset ι → ι → F2} (hf : ∀ Φ μ, f Φ μ ≠ 0 → μ ∈ Φ) {ε : Finset ι → Finset ι}
    (hε : ∀ Φ, ε Φ ⊆ Φ) :
    ∑ Φ, w Φ * G.growthRounds (f Φ) (ε Φ) ≤ 4 + 2 * Real.logb 2 N := by
  classical
  have h1 := UnionFind.expected_rounds_le_logb hΔ hΔ1 hw hp0 hp hN
    (by rwa [Fintype.card_coe])
  refine le_trans ?_ h1
  have h2 : ∑ Ψ, pushWeight G.edgeLab w Ψ * UnionFind.maxRounds G.ends G.IsOpen Ψ =
      ∑ Φ, w Φ * UnionFind.maxRounds G.ends G.IsOpen (labelSet G.edgeLab Φ) := by
    simp only [pushWeight, sum_mul]
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := labelSet G.edgeLab)
      fun _ _ => mem_univ _]
    exact sum_congr rfl fun Ψ _ => sum_congr rfl fun Φ hΦ => by rw [(mem_filter.1 hΦ).2]
  rw [h2]
  exact sum_le_sum fun Φ _ => mul_le_mul_of_nonneg_left
    (by exact_mod_cast growthRounds_le_maxRounds (hf Φ) (hε Φ)) (hw0 Φ)

end MatchingGraph
