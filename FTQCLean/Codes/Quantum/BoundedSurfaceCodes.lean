/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ClosedSurfaceCodes

/-!
# Surface codes on surfaces with rough and smooth boundaries

Gottesman (§17.1.4, 2026 draft, pp. 333–335) builds surface codes on surfaces with boundaries.
At a *rough* boundary edges dangle out to degree-`1` vertices that carry no `X_v`, and partial
faces `Z ⊗ Z ⊗ Z` join adjacent dangling edges; at a *smooth* boundary every edge connects back
into the graph and the face outside is "missing". Single defects are created or absorbed at a
boundary of the matching type, the dual graph exchanges the two types, and the distance is the
length of the shortest non-contractible loop or of the shortest path between two boundaries of
the same type. Holes of either type give more logical qubits (Fig. 17.12).

## The model

A `BoundedSurface.Cellulation V E F` is a graph (`ends`) whose edges each separate two faces
(`sides`), with `∂₁ ∂₂ = 0`. Every rough boundary component is collapsed to one vertex and every
smooth boundary component is capped by one face; `Cellulation.code R S` puts `X_v` on the
vertices outside `R` (the rough boundaries) and `Z_f` on the faces outside `S` (the smooth
boundaries). Its logical `Z` operators are the cycles relative to the rough boundaries modulo the
boundaries of faces avoiding the smooth ones (relative homology). `BoundedSurface.OpenCellulation`
is the picture of Fig. 17.11 itself, with dangling vertices labelled by their rough boundary and
partial faces, and `OpenCellulation.code_eq_collapse` shows that the collapse does not change the
code. `BoundedSurface.ofMap` turns a combinatorial map (a closed orientable surface,
`ClosedSurfaceCodes.lean`) into a cellulation, so that boundaries can be cut into any genus.

## Main results

* `Cellulation.defects_single_of_rough`, `Cellulation.dualDefects_single_of_smooth`,
  `OpenCellulation.xChecks_mulVec_single_dangling`: **single defects at a boundary** (p. 333). A
  `Z` error on a dangling edge makes one primal defect, on the interior end; an `X` error next to
  a smooth boundary makes one dual defect. `defects_single_of_interior` and
  `dualDefects_single_of_interior`: elsewhere (primal defects at a smooth boundary, dual defects at
  a rough one) they come in pairs. `card_defects_cast`, `even_card_defects_of_empty`: the parity
  of the number of defects is the parity of the number of ends on the rough boundaries.
  `defects_add_of_bd_eq_mark`: a defect moved into a rough boundary disappears.
* `Cellulation.dual`, `Cellulation.code_dual`, `OpenCellulation.code_dual_collapse`: **the dual
  graph with boundaries** (p. 334). Its vertices are all faces, missing faces and partial faces
  included; the dual of a smooth boundary is a rough boundary and vice versa, and the dual code is
  the code with `X` and `Z` exchanged.
* `Cellulation.indicator_mem_C_X_dual_of_isPath`, `Cellulation.indicator_not_mem_C_Z_of_isPath`:
  a `Z` string between two distinct rough boundaries is a nontrivial logical operator (p. 334).
* `Cellulation.zDistance_eq`, `Cellulation.xDistance_eq`, `Cellulation.distance_eq`: **the
  distance on a general bounded surface** (p. 334) is the least length of a nontrivial simple
  loop of the graph or of the dual graph, of a path between two distinct rough boundaries, or of
  a dual path between two distinct smooth boundaries.
* `Cellulation.numLogical_add`, `BoundedSurface.numLogical_ofMap`: **`k = 2g + (r - 1) + (s - 1)`**
  for a connected orientable surface of genus `g` with `r` rough and `s` smooth boundary
  components (truncated subtraction). With boundaries `k` can be odd (p. 335).
* `Cellulation.zDistance_eq_of_acyclic`, `Cellulation.xDistance_eq_of_acyclic`,
  `BoundedSurface.distance_ofMap_genus_zero`: **the exact distance of a planar code with holes**
  (p. 335): the least length of a loop separating the smooth holes (outer boundaries included),
  of a dual loop separating the rough ones, or of a path between two distinct holes of the same
  type. `Cellulation.zDistance_le_circumference`, `Cellulation.xDistance_le_circumference`: the
  circumference of any hole bounds the distance.
* `Cellulation.le_zDistance_of_dualPaths`, `Cellulation.le_xDistance_of_loops`,
  `BoundedSurface.vecMul_incid_eq_zero_iff_of_tree`,
  `BoundedSurface.incid_mul_transpose_eq_zero_of_local`: certificates for concrete surfaces
  (lower bounds from edge-disjoint paths and loops, connectivity from spanning trees).
* `BoundedSurface.Fig1711.distance`: the smallest patch of Fig. 17.11 is a `[[5, 1, 2]]` code.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
§17.1.4 (Figs. 17.11 and 17.12, Definition 17.2 for surfaces with boundaries).
-/

open Finset Matrix
open SurfaceCode.CombinatorialMap (indicator hammingNorm_indicator)

namespace BoundedSurface

/-! ### Graphs given by edge ends -/

section Graph

variable {V E : Type*} [DecidableEq V]

/-- The vertex–edge incidence matrix over `ℤ₂` of the graph whose edge `e` joins `(ends e).1`
and `(ends e).2`. A loop edge has a zero column. -/
def incid (ends : E → V × V) : Matrix V E F2 :=
  fun v e => EndpointPairing.mark (ends e).1 (ends e).2 v

variable (ends : E → V × V)

/-- The boundary of a set of edges (of a `Z` string): the vertices at which it has odd
degree. -/
abbrev bd [Fintype E] (z : E → F2) : V → F2 := incid ends *ᵥ z

theorem bd_single [Fintype E] [DecidableEq E] (e : E) :
    bd ends (Pi.single e 1) = EndpointPairing.mark (ends e).1 (ends e).2 := by
  rw [bd, mulVec_single_one]
  rfl

theorem bd_indicator [Fintype E] [DecidableEq E] (C : Finset E) :
    bd ends (indicator C) = ∑ e ∈ C, LabelledCycles.edgeMark ends e := by
  funext v
  simp only [mulVec, dotProduct, indicator, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_apply, incid, LabelledCycles.edgeMark]

/-- A **simple loop**: a single loop edge, or a cycle of distinct edges through distinct
vertices (`LabelledCycles.IsSimpleCycle`). -/
def IsLoop [DecidableEq E] (C : Finset E) : Prop :=
  (∃ e, C = {e} ∧ (ends e).1 = (ends e).2) ∨ LabelledCycles.IsSimpleCycle ends C

/-- A **simple path** from `u` to `v`: the distinct edges traversed by a vertex-simple walk from
`u` to `v`. -/
def IsPath [DecidableEq E] (C : Finset E) (u v : V) : Prop :=
  ∃ p : (⊤ : SimpleGraph V).Walk u v, p.IsPath ∧ ∃ ls : List E,
    ls.map (LabelledCycles.footprint ends) = p.edges ∧ ls.Nodup ∧ ls.toFinset = C

/-- A simple loop has no boundary. -/
theorem bd_indicator_of_isLoop [Fintype E] [DecidableEq E] {C : Finset E}
    (hC : IsLoop ends C) : bd ends (indicator C) = 0 := by
  rw [bd_indicator]
  rcases hC with ⟨e, rfl, he⟩ | ⟨r, -, -, p, -, ls, hls, hnd, hC⟩
  · rw [Finset.sum_singleton, LabelledCycles.edgeMark, EndpointPairing.mark, he]
    exact F2.vec_add_self _
  · rw [← hC, List.sum_toFinset _ hnd, List.map_cons, List.sum_cons,
      SurfaceCode.CombinatorialMap.sum_edgeMark_of_walk ends p ls hls]
    exact F2.vec_add_self _

/-- A simple path from `u` to `v` has boundary `{u, v}`. -/
theorem bd_indicator_of_isPath [Fintype E] [DecidableEq E] {C : Finset E} {u v : V}
    (hC : IsPath ends C u v) :
    bd ends (indicator C) = EndpointPairing.mark u v := by
  obtain ⟨p, -, ls, hls, hnd, rfl⟩ := hC
  rw [bd_indicator, List.sum_toFinset _ hnd,
    SurfaceCode.CombinatorialMap.sum_edgeMark_of_walk ends p ls hls]

omit [DecidableEq V] in
/-- The number of edges of a simple path is the length of the walk. -/
theorem card_of_isPath [DecidableEq E] {C : Finset E} {u v : V} (hC : IsPath ends C u v) :
    ∃ p : (⊤ : SimpleGraph V).Walk u v, p.IsPath ∧ C.card = p.length := by
  obtain ⟨p, hp, ls, hls, hnd, rfl⟩ := hC
  refine ⟨p, hp, ?_⟩
  rw [List.toFinset_card_of_nodup hnd, ← SimpleGraph.Walk.length_edges, ← hls, List.length_map]

/-- The mark of two distinct points is nonzero. -/
theorem mark_ne_zero {u v : V} (huv : u ≠ v) : EndpointPairing.mark u v ≠ 0 := by
  intro h
  have := congrFun h u
  simp [EndpointPairing.mark, Ne.symm huv] at this

/-! #### Extracting a path from an edge set with nonzero boundary -/

private theorem reachable_of_odd [Finite V] (S : Finset E)
    (good : ∀ i ∈ S, (ends i).1 ≠ (ends i).2) (u : V)
    (hu : (∑ i ∈ S, LabelledCycles.edgeMark ends i) u ≠ 0) :
    ∃ v ≠ u, (∑ i ∈ S, LabelledCycles.edgeMark ends i) v ≠ 0 ∧
      (LabelledCycles.graph ends S).Reachable u v := by
  classical
  let := Fintype.ofFinite V
  let G := LabelledCycles.graph ends S
  let K := univ.filter (G.Reachable u)
  set s := ∑ i ∈ S, LabelledCycles.edgeMark ends i with hs
  have mass (a b : V) : ∑ k ∈ K, EndpointPairing.mark a b k =
      (if a ∈ K then 1 else 0) + (if b ∈ K then 1 else 0) := by
    simp [EndpointPairing.mark, Pi.single_apply, sum_add_distrib]
  have zero (i) (hi : i ∈ S) : ∑ k ∈ K, LabelledCycles.edgeMark ends i k = 0 := by
    have adj : G.Adj (ends i).1 (ends i).2 := ⟨good i hi, i, hi, rfl⟩
    have iff : (ends i).1 ∈ K ↔ (ends i).2 ∈ K := by
      simp only [K, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.trans adj.reachable, fun h => h.trans adj.symm.reachable⟩
    simp only [LabelledCycles.edgeMark, mass, iff, F2.add_self]
  have parity : ∑ k ∈ K, s k = 0 := by
    simp only [hs, Finset.sum_apply]
    rw [sum_comm]
    exact sum_eq_zero zero
  have huK : u ∈ K := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.rfl⟩
  by_contra hno
  push Not at hno
  have hrest : ∀ k ∈ K.erase u, s k = 0 := by
    intro k hk
    obtain ⟨hku, hkK⟩ := mem_erase.1 hk
    by_contra hk0
    exact hno k hku hk0 (mem_filter.1 hkK).2 |>.elim
  rw [← Finset.add_sum_erase K s huK, Finset.sum_eq_zero hrest, add_zero] at parity
  exact hu parity

omit [DecidableEq V] in
private theorem lift_walk (S : Finset E) {u v : V}
    (p : (LabelledCycles.graph ends S).Walk u v) :
    ∃ ls : List E, (∀ i ∈ ls, i ∈ S) ∧ ls.map (LabelledCycles.footprint ends) = p.edges := by
  induction p with
  | nil => exact ⟨[], by simp, rfl⟩
  | @cons u v w adj p ih =>
    obtain ⟨_, i, hi, eq⟩ := adj
    obtain ⟨ls, mem, hp⟩ := ih
    refine ⟨i :: ls, ?_, ?_⟩
    · simpa using And.intro hi mem
    · change LabelledCycles.footprint ends i :: ls.map (LabelledCycles.footprint ends) =
        s(u, v) :: p.edges
      rw [eq, hp]

/-- **Extracting a path.** If an edge set has odd degree at `u`, it contains a simple path from
`u` to another vertex of odd degree. -/
theorem exists_isPath [Finite V] [DecidableEq E] (S : Finset E) (u : V)
    (hu : (∑ i ∈ S, LabelledCycles.edgeMark ends i) u ≠ 0) :
    ∃ v ≠ u, (∑ i ∈ S, LabelledCycles.edgeMark ends i) v ≠ 0 ∧
      ∃ C ⊆ S, IsPath ends C u v := by
  classical
  set S' := S.filter fun e => (ends e).1 ≠ (ends e).2 with hS'
  have hsum : ∑ i ∈ S', LabelledCycles.edgeMark ends i =
      ∑ i ∈ S, LabelledCycles.edgeMark ends i := by
    rw [hS', Finset.sum_filter_of_ne]
    intro e _ he
    refine fun heq => he ?_
    rw [LabelledCycles.edgeMark, EndpointPairing.mark, heq]
    exact F2.vec_add_self _
  rw [← hsum] at hu ⊢
  obtain ⟨v, hvu, hv, hreach⟩ := reachable_of_odd ends S'
    (fun i hi => (mem_filter.1 hi).2) u hu
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  obtain ⟨ls, mem, walk⟩ := lift_walk ends S' p
  have nd : ls.Nodup := List.Nodup.of_map _ (walk ▸ hp.edges_nodup)
  let route := p.transfer (⊤ : SimpleGraph V) (fun e he =>
    SimpleGraph.edgeSet_mono le_top (p.edges_subset_edgeSet he))
  refine ⟨v, hvu, hv, ls.toFinset, fun e he => ?_, route, ?_, ls, ?_, nd, rfl⟩
  · exact (mem_filter.1 (mem e (List.mem_toFinset.1 he))).1
  · exact SimpleGraph.Walk.IsPath.mk' (by simpa [route] using hp.support_nodup)
  · simpa [route] using walk

/-! #### Extracting a loop from a cycle outside a subspace -/

omit [DecidableEq V] in
private theorem list_sum_indicator [DecidableEq E] (cs : List (Finset E))
    (h : cs.Pairwise _root_.Disjoint) :
    (cs.map indicator).sum = fun e => if ∃ C ∈ cs, e ∈ C then 1 else 0 := by
  induction cs with
  | nil => funext e; simp
  | cons C cs ih =>
    rw [List.pairwise_cons] at h
    rw [List.map_cons, List.sum_cons, ih h.2]
    funext e
    by_cases hC : e ∈ C
    · have hn : ¬∃ C' ∈ cs, e ∈ C' := fun ⟨C', hC', heC'⟩ =>
        Finset.disjoint_left.mp (h.1 C' hC') hC heC'
      simp [indicator, hC, hn]
    · simp [indicator, hC]

/-- **Extracting a loop.** A cycle outside a subspace `W` contains a simple loop outside `W`: a
cycle splits into its loop edges and edge-disjoint simple cycles (`LabelledCycles.decompose`),
and if all of them lay in `W` so would their sum. -/
theorem exists_isLoop_not_mem [Finite V] [Fintype E] [DecidableEq E]
    (W : Submodule F2 (E → F2)) (z : E → F2)
    (hz : bd ends z = 0) (hnt : z ∉ W) :
    ∃ C, IsLoop ends C ∧ indicator C ∉ W ∧ C.card ≤ hammingNorm z := by
  classical
  set S := univ.filter fun e => z e ≠ 0 with hS
  have hzS : z = indicator S := by
    funext e
    rcases F2.eq_zero_or_eq_one (z e) with h | h <;> simp [indicator, hS, h]
  let loop : E → Prop := fun e => (ends e).1 = (ends e).2
  set Sl := S.filter loop
  set Sn := S.filter fun e => ¬loop e
  have hloop0 : ∑ e ∈ Sl, LabelledCycles.edgeMark ends e = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    rw [LabelledCycles.edgeMark, EndpointPairing.mark, (Finset.mem_filter.1 he).2]
    exact F2.vec_add_self _
  have heven : ∑ e ∈ Sn, LabelledCycles.edgeMark ends e = 0 := by
    have h := Finset.sum_filter_add_sum_filter_not S loop (LabelledCycles.edgeMark ends)
    have hS0 : ∑ e ∈ S, LabelledCycles.edgeMark ends e = 0 := by
      rw [← bd_indicator, ← hzS, hz]
    rw [hloop0, zero_add, hS0] at h
    exact h
  obtain ⟨cs, hdisj, hcyc, hcover⟩ := LabelledCycles.decompose ends Sn
    (fun e he => (Finset.mem_filter.1 he).2) heven
  by_contra hno
  simp only [not_exists, not_and, not_le] at hno
  apply hnt
  have hpiece : ∀ C ⊆ S, IsLoop ends C → indicator C ∈ W := by
    intro C hCS hC
    by_contra hb
    have := hno C hC hb
    have := Finset.card_le_card hCS
    have : S.card = hammingNorm z := rfl
    omega
  have hSl : indicator Sl = ∑ e ∈ Sl, indicator ({e} : Finset E) := by
    funext e
    rw [Finset.sum_apply]
    by_cases he : e ∈ Sl <;> simp [indicator, he]
  have hSn : indicator Sn = (cs.map indicator).sum := by
    rw [list_sum_indicator cs hdisj]
    funext e
    simp only [indicator, hcover]
  have hsplit : indicator S = indicator Sl + indicator Sn := by
    funext e
    by_cases h1 : e ∈ S <;> by_cases h2 : loop e <;> simp [indicator, Sl, Sn, h1, h2]
  rw [hzS, hsplit, hSl, hSn]
  refine W.add_mem (W.sum_mem fun e he => ?_) (list_sum_mem fun x hx => ?_)
  · refine hpiece {e} ?_ (Or.inl ⟨e, rfl, (Finset.mem_filter.1 he).2⟩)
    exact Finset.singleton_subset_iff.2 (Finset.mem_filter.1 he).1
  · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hx
    refine hpiece C (fun e he => ?_) (Or.inr (hcyc C hC))
    exact (Finset.mem_filter.1 ((hcover e).2 ⟨C, hC, he⟩)).1

end Graph

/-! ### Certificates -/

section Certificates

/-- The coboundary of a set of vertices on an edge: the sum over its two ends. -/
theorem vecMul_incid_apply {W E : Type*} [Fintype W] [DecidableEq W] (ends : E → W × W)
    (a : W → F2) (e : E) :
    (a ᵥ* incid ends) e = a (ends e).1 + a (ends e).2 := by
  simp [vecMul, dotProduct, incid, EndpointPairing.mark, Pi.single_apply, mul_add,
    Finset.sum_add_distrib]

/-- **Connectivity from a spanning tree.** If every vertex other than a root `v₀` has an edge to
a vertex of smaller depth, the only relations among the stars are the trivial ones. -/
theorem vecMul_incid_eq_zero_iff_of_tree {W E : Type*} [Fintype W] [DecidableEq W]
    (ends : E → W × W) (v₀ : W) (depth : W → ℕ)
    (htree : ∀ v, v ≠ v₀ → ∃ e, ((ends e).2 = v ∧ depth (ends e).1 < depth v) ∨
      ((ends e).1 = v ∧ depth (ends e).2 < depth v))
    (a : W → F2) : a ᵥ* incid ends = 0 ↔ a = 0 ∨ a = 1 := by
  constructor
  · intro ha
    have hedge : ∀ e, a (ends e).1 = a (ends e).2 := by
      intro e
      have := congrFun ha e
      rw [vecMul_incid_apply ends a e, Pi.zero_apply] at this
      rcases F2.eq_zero_or_eq_one (a (ends e).1) with h | h <;>
        rcases F2.eq_zero_or_eq_one (a (ends e).2) with h' | h' <;> simp_all
    have hconst : ∀ n, ∀ v, depth v = n → a v = a v₀ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro v hv
        by_cases hv₀ : v = v₀
        · rw [hv₀]
        · obtain ⟨e, ⟨h2, hd⟩ | ⟨h1, hd⟩⟩ := htree v hv₀
          · subst h2
            rw [← hedge e]
            exact ih _ (by omega) _ rfl
          · subst h1
            rw [hedge e]
            exact ih _ (by omega) _ rfl
    rcases F2.eq_zero_or_eq_one (a v₀) with h | h
    · left; funext v; rw [hconst _ v rfl, h]; rfl
    · right; funext v; rw [hconst _ v rfl, h]; rfl
  · rintro (rfl | rfl)
    · exact zero_vecMul _
    · funext e
      rw [vecMul_incid_apply ends 1 e]
      exact F2.add_self 1

/-- **Disjoint witnesses bound the weight.** If `z` has odd overlap with each of `d` vectors with
pairwise disjoint supports, then `z` has weight at least `d`. -/
theorem le_hammingNorm_of_disjoint {E : Type*} [Fintype E] {d : ℕ} (ys : Fin d → E → F2)
    (hdisj : ∀ i j, i ≠ j → ∀ q, ys i q = 0 ∨ ys j q = 0) (z : E → F2)
    (hodd : ∀ j, z ⬝ᵥ ys j ≠ 0) : d ≤ hammingNorm z := by
  classical
  have hex : ∀ j, ∃ q, z q ≠ 0 ∧ ys j q ≠ 0 := by
    intro j
    by_contra h
    push Not at h
    apply hodd j
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hq : z q = 0
    · rw [hq, zero_mul]
    · rw [h q hq, mul_zero]
  choose q hq using hex
  have hinj : Function.Injective q := by
    intro i j hij
    by_contra hne
    rcases hdisj i j hne (q i) with h | h
    · exact (hq i).2 h
    · rw [hij] at h; exact (hq j).2 h
  calc d = (univ.image q).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    _ ≤ (univ.filter fun i => z i ≠ 0).card :=
        Finset.card_le_card fun x hx => by
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hq j).1⟩
    _ = hammingNorm z := rfl

/-- **A local check of `∂₁ ∂₂ = 0`.** It suffices to check that each face boundary meets each
vertex star evenly for the vertices and faces of a common edge; all other pairs share no edge. -/
theorem incid_mul_transpose_eq_zero_of_local {W E G : Type*} [Fintype E] [DecidableEq W]
    [DecidableEq G] (ends : E → W × W) (sides : E → G × G)
    (h : ∀ e, ∑ e', incid ends (ends e).1 e' * incid sides (sides e).1 e' = 0 ∧
      ∑ e', incid ends (ends e).1 e' * incid sides (sides e).2 e' = 0 ∧
      ∑ e', incid ends (ends e).2 e' * incid sides (sides e).1 e' = 0 ∧
      ∑ e', incid ends (ends e).2 e' * incid sides (sides e).2 e' = 0) :
    incid ends * (incid sides)ᵀ = 0 := by
  ext v f
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [Matrix.transpose_apply]
  by_cases hex : ∃ e, (v = (ends e).1 ∨ v = (ends e).2) ∧ (f = (sides e).1 ∨ f = (sides e).2)
  · obtain ⟨e, hv, hf⟩ := hex
    rcases hv with rfl | rfl <;> rcases hf with rfl | rfl
    exacts [(h e).1, (h e).2.1, (h e).2.2.1, (h e).2.2.2]
  · push Not at hex
    refine Finset.sum_eq_zero fun e _ => ?_
    by_cases hv : v = (ends e).1 ∨ v = (ends e).2
    · obtain ⟨hf1, hf2⟩ := hex e hv
      have : incid sides f e = 0 := by
        simp [incid, EndpointPairing.mark, hf1, hf2]
      rw [this, mul_zero]
    · push Not at hv
      have : incid ends v e = 0 := by
        simp [incid, EndpointPairing.mark, hv.1, hv.2]
      rw [this, zero_mul]

end Certificates

/-! ### Linear algebra helpers -/

section Helpers

variable {ι κ : Type*}

/-- Extend a function on the complement of `T` by zero on `T`. -/
def extendZero [DecidableEq ι] (T : Finset ι) (c : {i // i ∉ T} → F2) : ι → F2 :=
  fun i => if h : i ∈ T then 0 else c ⟨i, h⟩

theorem extendZero_of_mem [DecidableEq ι] {T : Finset ι} (c : {i // i ∉ T} → F2) {i : ι}
    (hi : i ∈ T) : extendZero T c i = 0 := dite_eq_left_iff.2 fun h => absurd hi h

theorem extendZero_val [DecidableEq ι] {T : Finset ι} (c : {i // i ∉ T} → F2)
    (i : {i // i ∉ T}) : extendZero T c i.val = c i := by
  simp [extendZero, i.property]

/-- Combining the rows of `M` outside `T` is combining all rows with coefficients vanishing
on `T`. -/
theorem vecMul_submatrix_val [Fintype ι] [DecidableEq ι] (T : Finset ι) (M : Matrix ι κ F2) (c :
    {i // i ∉ T} → F2) :
    c ᵥ* M.submatrix Subtype.val id = extendZero T c ᵥ* M := by
  funext k
  simp only [vecMul, dotProduct, submatrix_apply, id]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∉ T)]
  have h0 : ∑ i : {i // ¬i ∉ T}, extendZero T c i.val * M i.val k = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [extendZero_of_mem c (not_not.1 i.property), zero_mul]
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [extendZero_val]

/-- The code generated by the rows outside `T` consists of the combinations of all rows with
coefficients vanishing on `T`. -/
theorem mem_ofGenerator_submatrix_iff [Fintype ι] (T : Finset ι) (M : Matrix ι κ F2)
    (x : κ → F2) :
    x ∈ LinearCode.ofGenerator (M.submatrix (Subtype.val : {i // i ∉ T} → ι) id) ↔
      ∃ a : ι → F2, (∀ i ∈ T, a i = 0) ∧ a ᵥ* M = x := by
  classical
  rw [LinearCode.mem_ofGenerator]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨extendZero T c, fun i hi => extendZero_of_mem c hi, (vecMul_submatrix_val T M c).symm⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun i => a i.val, ?_⟩
    rw [vecMul_submatrix_val]
    congr 1
    funext i
    by_cases hi : i ∈ T
    · rw [extendZero_of_mem _ hi, ha i hi]
    · exact extendZero_val (T := T) (fun i => a i.val) ⟨i, hi⟩

/-- Deleting no row does not change the row space. -/
theorem ofGenerator_submatrix_empty [Finite ι] (M : Matrix ι κ F2) :
    LinearCode.ofGenerator (M.submatrix (Subtype.val : {i // i ∉ (∅ : Finset ι)} → ι) id) =
      LinearCode.ofGenerator M := by
  have := Fintype.ofFinite ι
  ext x
  rw [mem_ofGenerator_submatrix_iff, LinearCode.mem_ofGenerator]
  simp

/-- **Rank after deleting rows.** If the only vanishing combinations of the rows of `M` are the
empty and the total one, deleting the rows in `T` leaves rank `|ι| - |T|` when `T` is nonempty
and `|ι| - 1` when it is empty. -/
theorem rank_submatrix_compl [Fintype ι] [Finite κ] [Nonempty ι] (M : Matrix ι κ F2)
    (h : ∀ a : ι → F2, a ᵥ* M = 0 ↔ a = 0 ∨ a = 1) (T : Finset ι) :
    (M.submatrix (Subtype.val : {i // i ∉ T} → ι) id).rank + (T.card - 1) + 1 =
      Fintype.card ι := by
  classical
  have := Fintype.ofFinite κ
  set M' := M.submatrix (Subtype.val : {i // i ∉ T} → ι) id
  have hcardT : Fintype.card {i // i ∉ T} = Fintype.card ι - T.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hle : T.card ≤ Fintype.card ι := Finset.card_le_univ T
  rcases T.eq_empty_or_nonempty with rfl | hT
  · have hne : Nonempty {i // i ∉ (∅ : Finset ι)} :=
      ⟨⟨Classical.arbitrary ι, Finset.notMem_empty _⟩⟩
    have h' : ∀ c : {i // i ∉ (∅ : Finset ι)} → F2, c ᵥ* M' = 0 ↔ c = 0 ∨ c = 1 := by
      intro c
      rw [vecMul_submatrix_val, h]
      have e0 : extendZero ∅ c = 0 ↔ c = 0 := by
        constructor
        · intro hc; funext i; rw [← extendZero_val c i, hc]; rfl
        · rintro rfl; funext i; simp [extendZero]
      have e1 : extendZero ∅ c = 1 ↔ c = 1 := by
        constructor
        · intro hc; funext i; rw [← extendZero_val c i, hc]; rfl
        · rintro rfl; funext i; simp [extendZero]
      rw [e0, e1]
    have := SurfaceCode.rank_eq_card_sub_one M' h'
    have hpos : 0 < Fintype.card ι := Fintype.card_pos
    simp only [Finset.card_empty, zero_tsub, add_zero] at hcardT ⊢
    omega
  · have hker : LinearMap.ker M'ᵀ.mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, vecMul_submatrix_val, h] at hc
      obtain ⟨t, ht⟩ := hT
      rcases hc with hc | hc
      · funext i
        rw [← extendZero_val c i, hc]
        rfl
      · have := congrFun hc t
        rw [extendZero_of_mem c ht] at this
        exact absurd this zero_ne_one
    have := Matrix.finrank_ker_mulVecLin_add_rank M'ᵀ
    rw [hker, finrank_bot, Matrix.rank_transpose, zero_add] at this
    have hTpos : 0 < T.card := hT.card_pos
    omega

/-- A CSS code with no logical qubit has no nontrivial logical `Z` operator. -/
theorem mem_C_Z_of_numLogical_eq_zero {ι : Type*} [Fintype ι] (C : CSSCode ι)
    (h0 : C.toStabCode.numLogical = 0) {z : ι → F2} (hz : z ∈ C.C_X.dual) : z ∈ C.C_Z := by
  by_contra hn
  have htop := CSSCode.zDistance_eq_top_iff.2 h0
  have hle : C.zDistance ≤ hammingNorm z :=
    iInf_le (fun z : {z // z ∈ C.C_X.dual ∧ z ∉ C.C_Z} => (hammingNorm z.val : ℕ∞)) ⟨z, hz, hn⟩
  rw [htop, top_le_iff] at hle
  exact ENat.natCast_ne_top _ hle

end Helpers

/-! ### Cellulated surfaces with rough and smooth boundaries -/

/-- A **cellulated surface**: a graph (edge `e` joins `(ends e).1` and `(ends e).2`) whose edges
each separate two faces (`(sides e).1` and `(sides e).2`), such that every face boundary meets
every vertex star evenly, `∂₁ ∂₂ = 0`.

Every rough boundary component of §17.1.4 is collapsed to a single vertex (its dangling degree-`1`
vertices identified; the partial faces `Z ⊗ Z ⊗ Z` then become genuine triangles through it), and
every smooth boundary component is capped by a single face, the "missing" face of the dual-graph
construction. `BoundedSurface.OpenCellulation` makes this collapse explicit. -/
structure Cellulation (V E F : Type*) [Fintype E] [DecidableEq V] [DecidableEq F] where
  /-- The two ends of each edge. -/
  ends : E → V × V
  /-- The two faces on either side of each edge. -/
  sides : E → F × F
  /-- Every face boundary is a cycle: `∂₁ ∂₂ = 0`. -/
  closed : incid ends * (incid sides)ᵀ = 0

namespace Cellulation

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq F]
  (K : Cellulation V E F)

/-- **The dual cellulation** (Definition 17.2 with boundaries): its vertices are the faces,
including the missing faces capping the smooth boundaries, and its faces are the vertices,
including the collapsed rough boundaries. -/
def dual : Cellulation F E V where
  ends := K.sides
  sides := K.ends
  closed := by
    have h := congrArg Matrix.transpose K.closed
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h

omit [Fintype V] [Fintype F] in
@[simp] theorem dual_dual : K.dual.dual = K := rfl

omit [Fintype V] [Fintype F] in
@[simp] theorem dual_ends : K.dual.ends = K.sides := rfl

omit [Fintype V] [Fintype F] in
@[simp] theorem dual_sides : K.dual.sides = K.ends := rfl

variable (R : Finset V) (S : Finset F)

/-- The `X_v` checks: the stars of the vertices off the rough boundaries. -/
def xChecks : Matrix {v // v ∉ R} E F2 := (incid K.ends).submatrix Subtype.val id

/-- The `Z_f` checks: the boundaries of the faces other than the missing faces of the smooth
boundaries. -/
def zChecks : Matrix {f // f ∉ S} E F2 := (incid K.sides).submatrix Subtype.val id

omit [Fintype V] [Fintype F] in
theorem xChecks_mul_zChecks_transpose : K.xChecks R * (K.zChecks S)ᵀ = 0 := by
  ext v f
  have := congrFun (congrFun K.closed v.val) f.val
  simpa [xChecks, zChecks, Matrix.mul_apply] using this

/-- **The surface code with boundaries** (§17.1.4): qubits on the edges, `X_v` on the stars of
the vertices not in `R` (the rough boundaries) and `Z_f` on the faces not in `S` (the smooth
boundaries).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/surface> -/
def code : CSSCode E :=
  CSSCode.ofCheck (K.xChecks R) (K.zChecks S) (K.xChecks_mul_zChecks_transpose R S)

/-- **The dual graph exchanges smooth and rough boundaries** (§17.1.4, p. 334): the surface code
of the dual cellulation, with the missing faces as its rough boundaries and the collapsed rough
boundaries as its missing faces, is the original code with `X` and `Z` exchanged. -/
theorem code_dual : K.dual.code S R = (K.code R S).dual := rfl

omit [Fintype V] [Fintype F] in
theorem dual_xChecks : K.dual.xChecks S = K.zChecks S := rfl

omit [Fintype V] [Fintype F] in
theorem dual_zChecks : K.dual.zChecks R = K.xChecks R := rfl

/-! #### Logical operators -/

omit [Fintype V] [Fintype F] in
theorem xChecks_mulVec (z : E → F2) (v : {v // v ∉ R}) :
    (K.xChecks R *ᵥ z) v = bd K.ends z v.val := rfl

/-- A `Z` operator commutes with the stabilizer exactly when its boundary lies on the rough
boundaries: it is a cycle relative to `R`. -/
theorem mem_C_X_dual_iff (z : E → F2) :
    z ∈ (K.code R S).C_X.dual ↔ ∀ v ∉ R, bd K.ends z v = 0 := by
  rw [code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  constructor
  · intro h v hv
    exact congrFun h ⟨v, hv⟩
  · intro h
    funext v
    exact h v.val v.property

/-- A `Z` operator is a stabilizer exactly when it is the boundary of a set of faces avoiding
the missing faces `S`. -/
theorem mem_C_Z_iff (z : E → F2) :
    z ∈ (K.code R S).C_Z ↔ ∃ a : F → F2, (∀ f ∈ S, a f = 0) ∧ a ᵥ* incid K.sides = z := by
  rw [code, CSSCode.ofCheck_C_Z]
  exact mem_ofGenerator_submatrix_iff S _ z

/-- An `X` operator commutes with the stabilizer exactly when its dual boundary lies on the
smooth boundaries. -/
theorem mem_C_Z_dual_iff (x : E → F2) :
    x ∈ (K.code R S).C_Z.dual ↔ ∀ f ∉ S, bd K.sides x f = 0 :=
  K.dual.mem_C_X_dual_iff S R x

theorem mem_C_X_iff (x : E → F2) :
    x ∈ (K.code R S).C_X ↔ ∃ a : V → F2, (∀ v ∈ R, a v = 0) ∧ a ᵥ* incid K.ends = x :=
  K.dual.mem_C_Z_iff S R x

omit [Fintype V] in
/-- A boundary of faces has no boundary. -/
theorem bd_vecMul_sides (a : F → F2) : bd K.ends (a ᵥ* incid K.sides) = 0 := by
  rw [bd, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, K.closed, Matrix.zero_mulVec]

/-- Every `Z` stabilizer is a cycle (it has no boundary, even on the rough boundaries). -/
theorem bd_eq_zero_of_mem_C_Z {z : E → F2} (hz : z ∈ (K.code R S).C_Z) : bd K.ends z = 0 := by
  obtain ⟨a, -, rfl⟩ := (K.mem_C_Z_iff R S z).1 hz
  exact K.bd_vecMul_sides a

/-- **A `Z` string ending on rough boundaries is a logical operator** (§17.1.4, p. 334). -/
theorem indicator_mem_C_X_dual_of_isPath [DecidableEq E] {C : Finset E} {r₁ r₂ : V} (h₁ : r₁ ∈ R)
    (h₂ : r₂ ∈ R)
    (hC : IsPath K.ends C r₁ r₂) : indicator C ∈ (K.code R S).C_X.dual := by
  rw [mem_C_X_dual_iff]
  intro v hv
  rw [bd_indicator_of_isPath K.ends hC]
  have h1 : v ≠ r₁ := fun h => hv (h ▸ h₁)
  have h2 : v ≠ r₂ := fun h => hv (h ▸ h₂)
  simp [EndpointPairing.mark, h1, h2]

/-- **A `Z` string joining two distinct rough boundaries is not a stabilizer** (§17.1.4,
p. 334): stabilizers are cycles, and its boundary is its two ends. -/
theorem indicator_not_mem_C_Z_of_isPath [DecidableEq E] {C : Finset E} {r₁ r₂ : V} (hne : r₁ ≠ r₂)
    (hC : IsPath K.ends C r₁ r₂) : indicator C ∉ (K.code R S).C_Z := by
  intro h
  have := K.bd_eq_zero_of_mem_C_Z R S h
  rw [bd_indicator_of_isPath K.ends hC] at this
  exact mark_ne_zero hne this

/-- A simple loop is a logical operator or a stabilizer. -/
theorem indicator_mem_C_X_dual_of_isLoop [DecidableEq E] {C : Finset E} (hC : IsLoop K.ends C) :
    indicator C ∈ (K.code R S).C_X.dual := by
  rw [mem_C_X_dual_iff]
  intro v _
  rw [bd_indicator_of_isLoop K.ends hC]
  rfl

/-! #### The distance -/

/-- **A logical `Z` operator with a nonzero boundary contains a path between two distinct rough
boundaries.** Its boundary lies on the rough boundaries; walking from one end inside its support
reaches another end. -/
theorem exists_isPath_of_bd_ne_zero [DecidableEq E] {z : E → F2}
    (hz : z ∈ (K.code R S).C_X.dual) (h0 : bd K.ends z ≠ 0) :
    ∃ C : Finset E, (∃ r₁ ∈ R, ∃ r₂ ∈ R, r₁ ≠ r₂ ∧ IsPath K.ends C r₁ r₂) ∧
      C.card ≤ hammingNorm z := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 h0
  set T := univ.filter fun e => z e ≠ 0 with hT
  have hzT : z = indicator T := by
    funext e
    rcases F2.eq_zero_or_eq_one (z e) with h | h <;> simp [indicator, hT, h]
  have hbd : bd K.ends z = ∑ e ∈ T, LabelledCycles.edgeMark K.ends e := by
    rw [← bd_indicator, ← hzT]
  rw [hbd] at hu
  obtain ⟨v, hvu, hv, C, hCT, hC⟩ := exists_isPath K.ends T u hu
  have hR : ∀ w, (∑ e ∈ T, LabelledCycles.edgeMark K.ends e) w ≠ 0 → w ∈ R := by
    intro w hw
    by_contra hwR
    rw [← hbd] at hw
    exact hw ((K.mem_C_X_dual_iff R S z).1 hz w hwR)
  exact ⟨C, ⟨u, hR u hu, v, hR v hv, hvu.symm, hC⟩, Finset.card_le_card hCT⟩

/-- **Which `Z` operators are nontrivial logical operators** (§17.1.4, p. 334): every logical `Z`
operator that is not a stabilizer contains, within its support, a simple loop that is not a
stabilizer or a simple path joining two distinct rough boundaries. -/
theorem exists_loop_or_path_of_logical [DecidableEq E] {z : E → F2}
    (hz : z ∈ (K.code R S).C_X.dual) (hnt : z ∉ (K.code R S).C_Z) :
    (∃ C : Finset E, IsLoop K.ends C ∧ indicator C ∉ (K.code R S).C_Z ∧
      C.card ≤ hammingNorm z) ∨
    ∃ C : Finset E, (∃ r₁ ∈ R, ∃ r₂ ∈ R, r₁ ≠ r₂ ∧ IsPath K.ends C r₁ r₂) ∧
      C.card ≤ hammingNorm z := by
  by_cases h0 : bd K.ends z = 0
  · exact Or.inl (exists_isLoop_not_mem K.ends _ z h0 hnt)
  · exact Or.inr (K.exists_isPath_of_bd_ne_zero R S hz h0)

/-- **The `Z` distance of a surface code with boundaries** (§17.1.4, p. 334): the length of the
shortest simple loop that is not a stabilizer (a homologically nontrivial loop of the surface
with the smooth boundaries cut out), or of the shortest simple path joining two distinct rough
boundaries, whichever is smaller. -/
theorem zDistance_eq [DecidableEq E] :
    (K.code R S).zDistance =
      min (⨅ C : {C : Finset E // IsLoop K.ends C ∧ indicator C ∉ (K.code R S).C_Z},
          (C.val.card : ℕ∞))
        (⨅ C : {C : Finset E // ∃ r₁ ∈ R, ∃ r₂ ∈ R, r₁ ≠ r₂ ∧ IsPath K.ends C r₁ r₂},
          (C.val.card : ℕ∞)) := by
  apply le_antisymm
  · refine le_min (le_iInf fun ⟨C, hC, hnt⟩ => ?_)
      (le_iInf fun ⟨C, r₁, h₁, r₂, h₂, hne, hC⟩ => ?_)
    · rw [← hammingNorm_indicator C]
      exact iInf_le_of_le ⟨indicator C, K.indicator_mem_C_X_dual_of_isLoop R S hC, hnt⟩ le_rfl
    · rw [← hammingNorm_indicator C]
      exact iInf_le_of_le ⟨indicator C, K.indicator_mem_C_X_dual_of_isPath R S h₁ h₂ hC,
        K.indicator_not_mem_C_Z_of_isPath R S hne hC⟩ le_rfl
  · rw [CSSCode.zDistance]
    refine le_iInf fun ⟨z, hz, hnt⟩ => ?_
    by_cases h0 : bd K.ends z = 0
    · obtain ⟨C, hC, hCnt, hcard⟩ := exists_isLoop_not_mem K.ends _ z h0 hnt
      exact min_le_left _ _ |>.trans (iInf_le_of_le ⟨C, hC, hCnt⟩ (by exact_mod_cast hcard))
    · obtain ⟨C, hC, hcard⟩ := K.exists_isPath_of_bd_ne_zero R S hz h0
      exact min_le_right _ _ |>.trans (iInf_le_of_le ⟨C, hC⟩ (by exact_mod_cast hcard))

/-- **The `X` distance of a surface code with boundaries**: the length of the shortest simple
loop of the dual graph that is not a stabilizer, or of the shortest simple dual path joining two
distinct smooth boundaries, whichever is smaller. -/
theorem xDistance_eq [DecidableEq E] :
    (K.code R S).xDistance =
      min (⨅ C : {C : Finset E // IsLoop K.sides C ∧ indicator C ∉ (K.code R S).C_X},
          (C.val.card : ℕ∞))
        (⨅ C : {C : Finset E // ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ IsPath K.sides C s₁ s₂},
          (C.val.card : ℕ∞)) :=
  K.dual.zDistance_eq S R

/-- **The distance of a surface code with boundaries** (§17.1.4, p. 334): the minimum over
nontrivial loops of the graph and of the dual graph, paths between distinct rough boundaries, and
dual paths between distinct smooth boundaries. -/
theorem distance_eq [DecidableEq E] :
    (K.code R S).toStabCode.distance =
      min (min (⨅ C : {C : Finset E // IsLoop K.sides C ∧ indicator C ∉ (K.code R S).C_X},
          (C.val.card : ℕ∞))
        (⨅ C : {C : Finset E // ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ IsPath K.sides C s₁ s₂},
          (C.val.card : ℕ∞)))
      (min (⨅ C : {C : Finset E // IsLoop K.ends C ∧ indicator C ∉ (K.code R S).C_Z},
          (C.val.card : ℕ∞))
        (⨅ C : {C : Finset E // ∃ r₁ ∈ R, ∃ r₂ ∈ R, r₁ ≠ r₂ ∧ IsPath K.ends C r₁ r₂},
          (C.val.card : ℕ∞))) := by
  rw [CSSCode.distance_toStabCode, xDistance_eq, zDistance_eq]

/-- The `Z` distance is at most the length of any path between two distinct rough
boundaries. -/
theorem zDistance_le_of_isPath [DecidableEq E] {C : Finset E} {r₁ r₂ : V} (h₁ : r₁ ∈ R)
    (h₂ : r₂ ∈ R)
    (hne : r₁ ≠ r₂) (hC : IsPath K.ends C r₁ r₂) : (K.code R S).zDistance ≤ C.card := by
  rw [zDistance_eq]
  exact min_le_right _ _ |>.trans (iInf_le_of_le ⟨C, r₁, h₁, r₂, h₂, hne, hC⟩ le_rfl)

/-- The `X` distance is at most the length of any dual path between two distinct smooth
boundaries. -/
theorem xDistance_le_of_isPath [DecidableEq E] {C : Finset E} {s₁ s₂ : F} (h₁ : s₁ ∈ S)
    (h₂ : s₂ ∈ S)
    (hne : s₁ ≠ s₂) (hC : IsPath K.sides C s₁ s₂) : (K.code R S).xDistance ≤ C.card :=
  K.dual.zDistance_le_of_isPath S R h₁ h₂ hne hC

/-! #### Defects at the boundaries -/

/-- The **primal defects** of a `Z` error `z`: the vertices off the rough boundaries whose
`X_v` anticommutes with `z`. (The dual defects of an `X` error `x` are `K.dual.defects S x`.) -/
def defects (z : E → F2) : Finset V := univ.filter fun v => v ∉ R ∧ bd K.ends z v ≠ 0

omit [Fintype F] in
theorem mem_defects {z : E → F2} {v : V} : v ∈ K.defects R z ↔ v ∉ R ∧ bd K.ends z v ≠ 0 := by
  simp [defects]

/-- The defects of `z` are the support of its syndrome. -/
theorem defects_eq_empty_iff (z : E → F2) :
    K.defects R z = ∅ ↔ z ∈ (K.code R S).C_X.dual := by
  rw [mem_C_X_dual_iff, Finset.eq_empty_iff_forall_notMem]
  simp only [mem_defects, not_and, not_not]

omit [Fintype F] in
/-- **A single `Z` error on a dangling edge creates a single defect** (§17.1.4, p. 333): an edge
from an interior vertex `u` to a rough boundary `r` gives one primal defect at `u` and none on
the rough boundary, which carries no `X_v`. -/
theorem defects_single_of_rough [DecidableEq E] {e : E} {u r : V} (he : K.ends e = (u, r))
    (hu : u ∉ R)
    (hr : r ∈ R) : K.defects R (Pi.single e 1) = {u} := by
  ext v
  rw [mem_defects, bd_single, he, Finset.mem_singleton]
  have hur : u ≠ r := fun h => hu (h ▸ hr)
  by_cases hvu : v = u
  · subst hvu
    simp [EndpointPairing.mark, hu, hur]
  · by_cases hvr : v = r
    · subst hvr; simp [hr, hvu]
    · simp [EndpointPairing.mark, hvu, hvr]

omit [Fintype F] in
/-- **Away from the rough boundaries a single `Z` error creates a pair of defects**, also along
a smooth boundary (§17.1.4: primal defects at a smooth boundary behave normally). -/
theorem defects_single_of_interior [DecidableEq E] {e : E} {u w : V} (he : K.ends e = (u, w))
    (hu : u ∉ R)
    (hw : w ∉ R) (huw : u ≠ w) : K.defects R (Pi.single e 1) = {u, w} := by
  ext v
  rw [mem_defects, bd_single, he, Finset.mem_insert, Finset.mem_singleton]
  by_cases hvu : v = u
  · subst hvu; simp [EndpointPairing.mark, hu, huw]
  · by_cases hvw : v = w
    · subst hvw; simp [EndpointPairing.mark, hw, hvu]
    · simp [EndpointPairing.mark, hvu, hvw]

omit [Fintype V] in
/-- **A single `X` error next to a smooth boundary creates a single dual defect**
(§17.1.4, p. 333, Fig. 17.11): an edge between a face `f` and a missing face `s` of a smooth
boundary gives one dual defect, on `f`. -/
theorem dualDefects_single_of_smooth [DecidableEq E] {e : E} {f s : F} (he : K.sides e = (f, s))
    (hf : f ∉ S)
    (hs : s ∈ S) : K.dual.defects S (Pi.single e 1) = {f} :=
  K.dual.defects_single_of_rough S he hf hs

omit [Fintype V] in
/-- Away from the smooth boundaries a single `X` error creates a pair of dual defects, also along
a rough boundary (§17.1.4: dual defects at a rough boundary behave normally). -/
theorem dualDefects_single_of_interior [DecidableEq E] {e : E} {f g : F} (he : K.sides e = (f, g))
    (hf : f ∉ S)
    (hg : g ∉ S) (hfg : f ≠ g) : K.dual.defects S (Pi.single e 1) = {f, g} :=
  K.dual.defects_single_of_interior S he hf hg hfg

omit [Fintype F] in
/-- Every edge has two ends: the boundary of any edge set has even total weight. -/
theorem sum_bd (z : E → F2) : ∑ v, bd K.ends z v = 0 := by
  simp only [bd, mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [← Finset.sum_mul]
  have : ∑ v, incid K.ends v e = 0 := by
    simp [incid, EndpointPairing.mark, Finset.sum_add_distrib, F2.add_self]
  rw [this, zero_mul]

omit [Fintype F] in
/-- **Defects come in pairs, up to the rough boundaries.** The parity of the number of primal
defects equals the parity of the number of ends of `z` on the rough boundaries. -/
theorem card_defects_cast (z : E → F2) :
    ((K.defects R z).card : F2) = ∑ r ∈ R, bd K.ends z r := by
  have htot := K.sum_bd z
  rw [← Finset.sum_compl_add_sum R] at htot
  have hdef : ∑ v ∈ Rᶜ, bd K.ends z v = ((K.defects R z).card : F2) := by
    rw [← Finset.sum_filter_ne_zero, Finset.card_eq_sum_ones, Nat.cast_sum]
    have hset : Rᶜ.filter (fun v => bd K.ends z v ≠ 0) = K.defects R z := by
      ext v; simp [defects]
    rw [hset]
    refine Finset.sum_congr rfl fun v hv => ?_
    rcases F2.eq_zero_or_eq_one (bd K.ends z v) with h | h
    · exact absurd h ((K.mem_defects R).1 hv).2
    · rw [h, Nat.cast_one]
  rw [← hdef]
  have := congrArg (· + ∑ r ∈ R, bd K.ends z r) htot
  simp only [zero_add, add_assoc, F2.add_self, add_zero] at this
  exact this

omit [Fintype F] in
/-- With no rough boundary, primal defects always come in pairs (§17.1.3). -/
theorem even_card_defects_of_empty (z : E → F2) : Even (K.defects ∅ z).card := by
  have h := K.card_defects_cast ∅ z
  rw [Finset.sum_empty] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

omit [Fintype F] in
/-- **A defect can be moved into a rough boundary and disappear** (§17.1.4, p. 333): applying a
`Z` string from `u` to a rough boundary toggles the defect at `u` and nothing else. -/
theorem defects_add_of_bd_eq_mark (z c : E → F2) {u r : V} (hu : u ∉ R) (hr : r ∈ R)
    (hc : bd K.ends c = EndpointPairing.mark u r) :
    K.defects R (z + c) = symmDiff (K.defects R z) {u} := by
  have hur : u ≠ r := fun h => hu (h ▸ hr)
  ext v
  rw [Finset.mem_symmDiff, mem_defects, mem_defects, Finset.mem_singleton, bd, mulVec_add, ← bd,
    ← bd, hc, Pi.add_apply]
  by_cases hvu : v = u
  · subst hvu
    rcases F2.eq_zero_or_eq_one (bd K.ends z v) with h | h <;>
      simp [EndpointPairing.mark, hu, hur, h, F2.add_self]
  · by_cases hvR : v ∈ R
    · simp [hvR, hvu]
    · have hvr : v ≠ r := fun h => hvR (h ▸ hr)
      simp [EndpointPairing.mark, hvu, hvr, hvR]

/-! #### The number of logical qubits -/

/-- **The number of logical qubits with boundaries.** If the only relations among the stars,
and among the face boundaries, are the total ones (the surface is connected), then
`k + V + F = E + (|R| - 1) + (|S| - 1) + 2`: each rough boundary beyond the first and each
smooth boundary beyond the first adds a logical qubit to the `E - V - F + 2` of the closed
surface. -/
theorem numLogical_add [Nonempty V] [Nonempty F]
    (hV : ∀ a : V → F2, a ᵥ* incid K.ends = 0 ↔ a = 0 ∨ a = 1)
    (hF : ∀ a : F → F2, a ᵥ* incid K.sides = 0 ↔ a = 0 ∨ a = 1) :
    (K.code R S).toStabCode.numLogical + Fintype.card V + Fintype.card F =
      Fintype.card E + (R.card - 1) + (S.card - 1) + 2 := by
  have h := CSSCode.numLogical_ofCheck_add (K.xChecks R) (K.zChecks S)
    (K.xChecks_mul_zChecks_transpose R S)
  have hX := rank_submatrix_compl _ hV R
  have hZ := rank_submatrix_compl _ hF S
  change (K.code R S).toStabCode.numLogical + (K.xChecks R).rank + (K.zChecks S).rank =
    Fintype.card E at h
  change (K.xChecks R).rank + (R.card - 1) + 1 = Fintype.card V at hX
  change (K.zChecks S).rank + (S.card - 1) + 1 = Fintype.card F at hZ
  omega

/-- Without boundaries the code is the closed-surface code. -/
theorem code_empty_C_X : (K.code ∅ S).C_X = LinearCode.ofGenerator (incid K.ends) :=
  ofGenerator_submatrix_empty _

theorem code_empty_C_Z : (K.code R ∅).C_Z = LinearCode.ofGenerator (incid K.sides) :=
  ofGenerator_submatrix_empty _

/-! #### Surfaces whose closed-up surface is a sphere: the exact distance formula -/

section Sphere

/-- **Which boundaries of faces are stabilizers.** On a connected surface the boundary of a set
`a` of faces is a `Z` stabilizer exactly when `a` contains none of the missing faces or all of
them. -/
theorem vecMul_sides_mem_C_Z_iff (hF : ∀ a : F → F2, a ᵥ* incid K.sides = 0 ↔ a = 0 ∨ a = 1)
    (a : F → F2) :
    a ᵥ* incid K.sides ∈ (K.code R S).C_Z ↔ (∀ s ∈ S, a s = 0) ∨ ∀ s ∈ S, a s = 1 := by
  rw [mem_C_Z_iff]
  constructor
  · rintro ⟨a', ha', heq⟩
    have h := (hF (a + a')).1 (by rw [add_vecMul, heq, F2.vec_add_self])
    rcases h with h | h
    · left
      intro s hs
      have := congrFun h s
      rw [Pi.add_apply, ha' s hs, add_zero] at this
      exact this
    · right
      intro s hs
      have := congrFun h s
      rw [Pi.add_apply, ha' s hs, add_zero] at this
      exact this
  · rintro (h | h)
    · exact ⟨a, h, rfl⟩
    · refine ⟨a + 1, fun s hs => by rw [Pi.add_apply, h s hs]; rfl, ?_⟩
      rw [add_vecMul, (hF 1).2 (Or.inr rfl), add_zero]

/-- **The loop around a smooth hole is a logical operator** (§17.1.4, p. 334): if there is
another smooth boundary, the boundary of a missing face `s` (a loop of `Z` around the hole) is a
nontrivial logical operator, so the `Z` distance is at most the circumference of the hole. -/
theorem zDistance_le_circumference
    (hF : ∀ a : F → F2, a ᵥ* incid K.sides = 0 ↔ a = 0 ∨ a = 1) {s s' : F} (hs : s ∈ S)
    (hs' : s' ∈ S) (hne : s' ≠ s) :
    (K.code R S).zDistance ≤ hammingNorm (Pi.single s 1 ᵥ* incid K.sides) := by
  refine iInf_le_of_le ⟨Pi.single s 1 ᵥ* incid K.sides, ?_, ?_⟩ le_rfl
  · rw [mem_C_X_dual_iff]
    intro v _
    rw [K.bd_vecMul_sides]
    rfl
  · rw [K.vecMul_sides_mem_C_Z_iff R S hF]
    rintro (h | h)
    · simpa using h s hs
    · simpa [Pi.single_apply, hne] using h s' hs'

/-- **The dual loop around a rough hole is a logical operator**: if there is another rough
boundary, the coboundary of a rough vertex `r` (the `X` operators on the edges at `r`) is a
nontrivial logical operator, so the `X` distance is at most the circumference of the hole. -/
theorem xDistance_le_circumference
    (hV : ∀ a : V → F2, a ᵥ* incid K.ends = 0 ↔ a = 0 ∨ a = 1) {r r' : V} (hr : r ∈ R)
    (hr' : r' ∈ R) (hne : r' ≠ r) :
    (K.code R S).xDistance ≤ hammingNorm (Pi.single r 1 ᵥ* incid K.ends) :=
  K.dual.zDistance_le_circumference S R hV hr hr' hne

/-- **The exact `Z` distance when the closed-up surface is a sphere** (§17.1.4, p. 335, holes):
if every cycle of the closed-up surface bounds (`H₁ = 0`), the `Z` distance is the least length
of a loop separating the smooth boundaries (the boundary of a set of faces containing some but
not all missing faces) or of a path joining two distinct rough boundaries. -/
theorem zDistance_eq_of_acyclic [DecidableEq E]
    (hF : ∀ a : F → F2, a ᵥ* incid K.sides = 0 ↔ a = 0 ∨ a = 1)
    (hacyc : ∀ z : E → F2, bd K.ends z = 0 → ∃ a : F → F2, a ᵥ* incid K.sides = z) :
    (K.code R S).zDistance =
      min (⨅ a : {a : F → F2 // (∃ s ∈ S, a s = 1) ∧ ∃ s ∈ S, a s = 0},
          (hammingNorm (a.val ᵥ* incid K.sides) : ℕ∞))
        (⨅ C : {C : Finset E // ∃ r₁ ∈ R, ∃ r₂ ∈ R, r₁ ≠ r₂ ∧ IsPath K.ends C r₁ r₂},
          (C.val.card : ℕ∞)) := by
  apply le_antisymm
  · refine le_min (le_iInf fun ⟨a, ⟨s₁, hs₁, h₁⟩, ⟨s₀, hs₀, h₀⟩⟩ => ?_)
      (le_iInf fun ⟨C, r₁, h₁, r₂, h₂, hne, hC⟩ => ?_)
    · refine iInf_le_of_le ⟨a ᵥ* incid K.sides, ?_, ?_⟩ le_rfl
      · rw [mem_C_X_dual_iff]
        intro v _
        rw [K.bd_vecMul_sides]
        rfl
      · rw [K.vecMul_sides_mem_C_Z_iff R S hF]
        rintro (h | h)
        · rw [h s₁ hs₁] at h₁; exact zero_ne_one h₁
        · rw [h s₀ hs₀] at h₀; exact one_ne_zero h₀
    · rw [← hammingNorm_indicator C]
      exact iInf_le_of_le ⟨indicator C, K.indicator_mem_C_X_dual_of_isPath R S h₁ h₂ hC,
        K.indicator_not_mem_C_Z_of_isPath R S hne hC⟩ le_rfl
  · rw [CSSCode.zDistance]
    refine le_iInf fun ⟨z, hz, hnt⟩ => ?_
    by_cases h0 : bd K.ends z = 0
    · obtain ⟨a, rfl⟩ := hacyc z h0
      have hsep : (∃ s ∈ S, a s = 1) ∧ ∃ s ∈ S, a s = 0 := by
        rw [K.vecMul_sides_mem_C_Z_iff R S hF] at hnt
        push Not at hnt
        obtain ⟨⟨s₁, hs₁, h₁⟩, ⟨s₀, hs₀, h₀⟩⟩ := hnt
        exact ⟨⟨s₁, hs₁, (F2.eq_zero_or_eq_one _).resolve_left h₁⟩,
          ⟨s₀, hs₀, (F2.eq_zero_or_eq_one _).resolve_right h₀⟩⟩
      exact min_le_left _ _ |>.trans (iInf_le_of_le ⟨a, hsep⟩ le_rfl)
    · obtain ⟨C, hC, hcard⟩ := K.exists_isPath_of_bd_ne_zero R S hz h0
      exact min_le_right _ _ |>.trans (iInf_le_of_le ⟨C, hC⟩ (by exact_mod_cast hcard))

/-- **The exact `X` distance when the closed-up surface is a sphere**: the least length of a dual
loop separating the rough boundaries (the coboundary of a set of vertices containing some but not
all rough boundaries) or of a dual path joining two distinct smooth boundaries. -/
theorem xDistance_eq_of_acyclic [DecidableEq E]
    (hV : ∀ a : V → F2, a ᵥ* incid K.ends = 0 ↔ a = 0 ∨ a = 1)
    (hcoacyc : ∀ x : E → F2, bd K.sides x = 0 → ∃ b : V → F2, b ᵥ* incid K.ends = x) :
    (K.code R S).xDistance =
      min (⨅ b : {b : V → F2 // (∃ r ∈ R, b r = 1) ∧ ∃ r ∈ R, b r = 0},
          (hammingNorm (b.val ᵥ* incid K.ends) : ℕ∞))
        (⨅ C : {C : Finset E // ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧ IsPath K.sides C s₁ s₂},
          (C.val.card : ℕ∞)) :=
  K.dual.zDistance_eq_of_acyclic S R hV hcoacyc

/-! #### Certificates for concrete surfaces -/

variable (R : Finset V) (S : Finset F)

/-- **Every cycle bounds** when the closed-up surface encodes nothing (`H₁ = 0`). -/
theorem acyclic_of_numLogical_eq_zero (h0 : (K.code ∅ ∅).toStabCode.numLogical = 0)
    (z : E → F2) (hz : bd K.ends z = 0) : ∃ a : F → F2, a ᵥ* incid K.sides = z := by
  have hz' : z ∈ (K.code ∅ ∅).C_X.dual := by
    rw [mem_C_X_dual_iff]; intro v _; rw [hz]; rfl
  have := (K.mem_C_Z_iff ∅ ∅ z).1 (mem_C_Z_of_numLogical_eq_zero _ h0 hz')
  obtain ⟨a, -, ha⟩ := this
  exact ⟨a, ha⟩

/-- **Every dual cycle is a coboundary** when the closed-up surface encodes nothing. -/
theorem coacyclic_of_numLogical_eq_zero (h0 : (K.code ∅ ∅).toStabCode.numLogical = 0)
    (x : E → F2) (hx : bd K.sides x = 0) : ∃ b : V → F2, b ᵥ* incid K.ends = x :=
  K.dual.acyclic_of_numLogical_eq_zero (by rw [code_dual, CSSCode.numLogical_dual, h0]) x hx

/-- A `Z` operator whose boundary is two distinct rough boundaries is a nontrivial logical
operator: the `Z` distance is at most its weight. -/
theorem zDistance_le_of_bd_eq_mark {r₁ r₂ : V} (h₁ : r₁ ∈ R) (h₂ : r₂ ∈ R) (hne : r₁ ≠ r₂)
    {z : E → F2} (hz : bd K.ends z = EndpointPairing.mark r₁ r₂) :
    (K.code R S).zDistance ≤ hammingNorm z := by
  refine iInf_le_of_le ⟨z, ?_, fun hmem => ?_⟩ le_rfl
  · rw [mem_C_X_dual_iff]
    intro v hv
    have h1 : v ≠ r₁ := fun h => hv (h ▸ h₁)
    have h2 : v ≠ r₂ := fun h => hv (h ▸ h₂)
    rw [hz]
    simp [EndpointPairing.mark, h1, h2]
  · have := K.bd_eq_zero_of_mem_C_Z R S hmem
    rw [hz] at this
    exact mark_ne_zero hne this

/-- An `X` operator whose dual boundary is two distinct smooth boundaries is a nontrivial
logical operator: the `X` distance is at most its weight. -/
theorem xDistance_le_of_bd_eq_mark {s₁ s₂ : F} (h₁ : s₁ ∈ S) (h₂ : s₂ ∈ S) (hne : s₁ ≠ s₂)
    {x : E → F2} (hx : bd K.sides x = EndpointPairing.mark s₁ s₂) :
    (K.code R S).xDistance ≤ hammingNorm x :=
  K.dual.zDistance_le_of_bd_eq_mark S R h₁ h₂ hne hx

/-- **Lower bound on the `Z` distance of a code with smooth holes from disjoint dual paths.** On
a surface whose cycles all bound, with only smooth boundaries, if every smooth boundary `s` other
than a base one `s₀` is joined to `s₀` by `d` edge-disjoint dual paths, then every nontrivial
logical `Z` operator (a loop separating the smooth boundaries) crosses `d` of them. -/
theorem le_zDistance_of_dualPaths (hF : ∀ a : F → F2, a ᵥ* incid K.sides = 0 ↔ a = 0 ∨ a = 1)
    (hacyc : ∀ z : E → F2, bd K.ends z = 0 → ∃ a : F → F2, a ᵥ* incid K.sides = z)
    {s₀ : F} {d : ℕ}
    (cert : ∀ s ∈ S, s ≠ s₀ → ∃ P : Fin d → E → F2,
      (∀ j, bd K.sides (P j) = EndpointPairing.mark s s₀) ∧
        ∀ i j, i ≠ j → ∀ q, P i q = 0 ∨ P j q = 0) :
    (d : ℕ∞) ≤ (K.code ∅ S).zDistance := by
  refine CSSCode.le_zDistance_iff.2 fun z hz hw => ?_
  by_contra hnt
  obtain ⟨a, rfl⟩ := hacyc z (by
    funext v; exact (K.mem_C_X_dual_iff ∅ S _).1 hz v (Finset.notMem_empty v))
  rw [K.vecMul_sides_mem_C_Z_iff ∅ S hF] at hnt
  push Not at hnt
  obtain ⟨⟨s₁, hs₁, h₁⟩, ⟨s₂, hs₂, h₂⟩⟩ := hnt
  have hex : ∃ s ∈ S, s ≠ s₀ ∧ a s ≠ a s₀ := by
    rcases F2.eq_zero_or_eq_one (a s₀) with h | h
    · refine ⟨s₁, hs₁, fun he => h₁ (by rw [he]; exact h), by rw [h]; exact h₁⟩
    · refine ⟨s₂, hs₂, fun he => h₂ (by rw [he]; exact h), by rw [h]; exact h₂⟩
  obtain ⟨s, hs, hss₀, has⟩ := hex
  obtain ⟨P, hP, hdisj⟩ := cert s hs hss₀
  refine absurd (le_hammingNorm_of_disjoint P hdisj _ fun j => ?_) (not_le.2 hw)
  rw [← Matrix.dotProduct_mulVec, ← bd, hP j]
  simp only [EndpointPairing.mark, dotProduct_add, dotProduct_single, mul_one]
  intro h
  apply has
  rcases F2.eq_zero_or_eq_one (a s) with h' | h' <;>
    rcases F2.eq_zero_or_eq_one (a s₀) with h'' | h'' <;> simp_all

/-- **Lower bound on the `X` distance of a code with smooth holes from disjoint loops.** On a
surface whose dual cycles are all coboundaries, with only smooth boundaries, if every smooth
boundary `s` other than a base one `s₀` is surrounded by `d` edge-disjoint loops (boundaries of
sets of faces containing `s` and no other smooth boundary), then every nontrivial logical `X`
operator crosses `d` of them. -/
theorem le_xDistance_of_loops
    (hcoacyc : ∀ x : E → F2, bd K.sides x = 0 → ∃ b : V → F2, b ᵥ* incid K.ends = x)
    {s₀ : F} {d : ℕ}
    (cert : ∀ s ∈ S, s ≠ s₀ → ∃ A : Fin d → F → F2,
      (∀ j, A j s = 1) ∧ (∀ j, ∀ s' ∈ S, s' ≠ s → A j s' = 0) ∧
        ∀ i j, i ≠ j → ∀ q, (A i ᵥ* incid K.sides) q = 0 ∨ (A j ᵥ* incid K.sides) q = 0) :
    (d : ℕ∞) ≤ (K.code ∅ S).xDistance := by
  refine CSSCode.le_xDistance_iff.2 fun x hx hw => ?_
  by_contra hnt
  have hout : ∀ f ∉ S, bd K.sides x f = 0 := (K.mem_C_Z_dual_iff ∅ S x).1 hx
  have hne0 : bd K.sides x ≠ 0 := by
    intro h0
    obtain ⟨b, rfl⟩ := hcoacyc x h0
    exact hnt ((K.mem_C_X_iff ∅ S _).2 ⟨b, fun v hv => absurd hv (Finset.notMem_empty v), rfl⟩)
  have hex : ∃ s ∈ S, s ≠ s₀ ∧ bd K.sides x s = 1 := by
    by_contra hno
    push Not at hno
    apply hne0
    have hsupp : ∀ f, f ≠ s₀ → bd K.sides x f = 0 := by
      intro f hf
      by_cases hfS : f ∈ S
      · exact (F2.eq_zero_or_eq_one _).resolve_right (hno f hfS hf)
      · exact hout f hfS
    have hsum : ∑ f, bd K.sides x f = 0 := K.dual.sum_bd x
    rw [Finset.sum_eq_single s₀ (fun f _ hf => hsupp f hf) (by simp)] at hsum
    funext f
    by_cases hf : f = s₀
    · rw [hf]; exact hsum
    · exact hsupp f hf
  obtain ⟨s, hs, hss₀, hxs⟩ := hex
  obtain ⟨A, hAs, hAS, hdisj⟩ := cert s hs hss₀
  refine absurd (le_hammingNorm_of_disjoint (fun j => A j ᵥ* incid K.sides) hdisj _
    fun j => ?_) (not_le.2 hw)
  rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, ← bd, dotProduct,
    Finset.sum_eq_single s, hAs j, hxs, one_mul]
  · exact one_ne_zero
  · intro f _ hfs
    by_cases hf : f ∈ S
    · rw [hAS j f hf hfs, zero_mul]
    · rw [hout f hf, mul_zero]
  · exact fun h => absurd (Finset.mem_univ s) h

end Sphere

end Cellulation

/-! ### The book's picture: dangling edges and partial faces -/

/-- Collapse every dangling vertex of a rough boundary `b` to a single vertex `Sum.inr b`. -/
def collapseV {V B : Type*} (tip : V → Option B) (v : V) : V ⊕ B :=
  match tip v with
  | some b => .inr b
  | none => .inl v

/-- **A cellulated surface with boundaries as drawn in Fig. 17.11.** A rough boundary is a
contiguous group of dangling degree-`1` vertices (`tip v = some b` for the boundary `b`); the
partial faces `Z ⊗ Z ⊗ Z` of two adjacent dangling edges and the edge joining them are faces. A
smooth boundary is drawn with all edges connecting back into the graph, and its "missing" face is
one of the faces (it will carry no check). The face boundaries need only be cycles once the
dangling vertices of each rough boundary are identified: a partial face meets its rough boundary
in two dangling ends. -/
structure OpenCellulation (V E F B : Type*) [Fintype E] [DecidableEq V] [DecidableEq F]
    [DecidableEq B] where
  /-- The two ends of each edge. -/
  ends : E → V × V
  /-- The two faces (partial faces and missing faces included) on either side of each edge. -/
  sides : E → F × F
  /-- The rough boundary on which a dangling vertex lies; `none` for an interior vertex. -/
  tip : V → Option B
  /-- Every face boundary is a cycle once each rough boundary is collapsed to a point. -/
  closed : incid (fun e => (collapseV tip (ends e).1, collapseV tip (ends e).2)) *
    (incid sides)ᵀ = 0

namespace OpenCellulation

variable {V E F B : Type*} [Fintype V] [Fintype E] [Fintype F] [Fintype B] [DecidableEq V]
  [DecidableEq F] [DecidableEq B] (O : OpenCellulation V E F B)

/-- The cellulation obtained by collapsing each rough boundary to a single vertex. -/
def collapse : Cellulation (V ⊕ B) E F where
  ends := fun e => (collapseV O.tip (O.ends e).1, collapseV O.tip (O.ends e).2)
  sides := O.sides
  closed := O.closed

/-- The rough part of the collapsed cellulation: the collapsed rough boundaries (and the dangling
vertices themselves, which are isolated after the collapse). -/
def roughSet : Finset (V ⊕ B) :=
  univ.filter fun x => x.elim (fun v => (O.tip v).isSome) (fun _ => true) = true

omit [Fintype V] [Fintype F] [Fintype B] in
/-- At an interior vertex the collapse changes nothing. -/
theorem incid_collapse_inl {v : V} (hv : O.tip v = none) (e : E) :
    incid O.collapse.ends (Sum.inl v) e = incid O.ends v e := by
  have key : ∀ a : V, (Pi.single (collapseV O.tip a) 1 : V ⊕ B → F2) (Sum.inl v) =
      (Pi.single a 1 : V → F2) v := by
    intro a
    unfold collapseV
    rcases ha : O.tip a with _ | b
    · by_cases hav : v = a
      · subst hav; simp
      · simp [hav]
    · have hav : v ≠ a := fun h => by rw [h, ha] at hv; cases hv
      simp [hav]
  simp only [incid, collapse, EndpointPairing.mark, Pi.add_apply, key]

/-- The `X_v` checks of Fig. 17.11: the stars of the vertices that are not dangling. -/
def xChecks : Matrix {v // O.tip v = none} E F2 := (incid O.ends).submatrix Subtype.val id

/-- The `Z_f` checks: all faces, partial faces included, except the missing faces `S`. -/
def zChecks (S : Finset F) : Matrix {f // f ∉ S} E F2 := (incid O.sides).submatrix Subtype.val id

omit [Fintype V] [Fintype F] [Fintype B] in
theorem xChecks_mul_zChecks_transpose (S : Finset F) : O.xChecks * (O.zChecks S)ᵀ = 0 := by
  ext v f
  have h := congrFun (congrFun O.collapse.closed (Sum.inl v.val)) f.val
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
    O.incid_collapse_inl v.property] at h
  simpa [xChecks, zChecks, Matrix.mul_apply, collapse] using h

/-- **The surface code of Fig. 17.11**: `X_v` on the stars of the non-dangling vertices, `Z_f` on
the faces and partial faces other than the missing faces `S` of the smooth boundaries. -/
def code (S : Finset F) : CSSCode E :=
  CSSCode.ofCheck O.xChecks (O.zChecks S) (O.xChecks_mul_zChecks_transpose S)

/-- **Collapsing the rough boundaries does not change the code**, so every result on
`Cellulation` applies to the picture of Fig. 17.11. -/
theorem code_eq_collapse (S : Finset F) : O.code S = O.collapse.code O.roughSet S := by
  refine CSSCode.ext ?_ rfl
  change Submodule.span F2 (Set.range O.xChecks.row) =
    Submodule.span F2 (Set.range (O.collapse.xChecks O.roughSet).row)
  congr 1
  ext r
  constructor
  · rintro ⟨⟨v, hv⟩, rfl⟩
    refine ⟨⟨Sum.inl v, by simp [roughSet, hv]⟩, ?_⟩
    funext e
    exact O.incid_collapse_inl hv e
  · rintro ⟨⟨x, hx⟩, rfl⟩
    cases x with
    | inl v =>
      have hv : O.tip v = none := by simpa [roughSet] using hx
      refine ⟨⟨v, hv⟩, ?_⟩
      funext e
      exact (O.incid_collapse_inl hv e).symm
    | inr b => exact absurd (by simp [roughSet]) hx

/-- **The dual graph with boundaries** (§17.1.4, p. 334): its vertices are all the faces,
including the missing faces at the smooth boundaries and the partial faces at the rough ones;
the missing faces are its rough boundaries and the collapsed rough boundaries its missing faces.
Its surface code is the code of Fig. 17.11 with `X` and `Z` exchanged. -/
theorem code_dual_collapse (S : Finset F) :
    O.collapse.dual.code S O.roughSet = (O.code S).dual := by
  rw [Cellulation.code_dual, code_eq_collapse]

omit [Fintype V] [Fintype F] [Fintype B] in
/-- **A `Z` error on a dangling edge creates a single defect** (§17.1.4, p. 333): its syndrome is
a single `X_v` at the interior end, and nothing at the dangling end, which has no `X_v`. -/
theorem xChecks_mulVec_single_dangling [DecidableEq E] {e : E} {u t : V} {b : B}
    (he : O.ends e = (u, t)) (hu : O.tip u = none) (ht : O.tip t = some b) :
    O.xChecks *ᵥ Pi.single e 1 = Pi.single (⟨u, hu⟩ : {v // O.tip v = none}) 1 := by
  funext ⟨v, hv⟩
  rw [mulVec_single_one]
  change incid O.ends v e = _
  have hvt : v ≠ t := fun h => by rw [h, ht] at hv; cases hv
  by_cases hvu : v = u
  · subst hvu
    simp [incid, he, EndpointPairing.mark, hvt]
  · have : (⟨v, hv⟩ : {v // O.tip v = none}) ≠ ⟨u, hu⟩ := fun h => hvu (congrArg Subtype.val h)
    simp [incid, he, EndpointPairing.mark, hvu, hvt, this]

end OpenCellulation

/-! ### Cellulations from combinatorial maps: `k = 2g + (r - 1) + (s - 1)` -/

section Maps

open SurfaceCode SurfaceCode.CombinatorialMap

variable {D : Type} [Fintype D] [DecidableEq D] (M : CombinatorialMap D)

/-- The cellulation of a closed orientable surface given by a combinatorial map. -/
noncomputable def ofMap : Cellulation M.Vertex M.Edge M.Face where
  ends := M.ends
  sides := M.dual.ends
  closed := by
    have h1 : incid M.ends = M.starCheck := by
      funext v e; exact (M.starCheck_apply v e).symm
    have h2 : (incid M.dual.ends : Matrix M.Face M.Edge F2) = M.faceCheck := by
      funext f e; exact (M.dual.starCheck_apply f e).symm
    rw [h1, h2]
    exact M.starCheck_mul_faceCheck_transpose

theorem incid_ofMap_ends : incid (ofMap M).ends = M.starCheck := by
  funext v e; exact (M.starCheck_apply v e).symm

theorem incid_ofMap_sides : incid (ofMap M).sides = M.faceCheck := by
  funext f e; exact (M.dual.starCheck_apply f e).symm

/-- Without boundaries the cellulation gives the closed surface code. -/
theorem ofMap_code_empty : (ofMap M).code ∅ ∅ = M.code := by
  refine CSSCode.ext ?_ ?_
  · rw [Cellulation.code_empty_C_X, incid_ofMap_ends]; rfl
  · rw [Cellulation.code_empty_C_Z, incid_ofMap_sides]; rfl

/-- **The number of logical qubits of a surface code with boundaries** (§17.1.4): a connected
orientable surface of genus `g` with `r` rough and `s` smooth boundary components (holes
included) encodes `2g + (r - 1) + (s - 1)` qubits, where `r - 1` and `s - 1` are truncated at
`0`. For example a disk with two rough and two smooth sides (Fig. 17.11: the two smooth sides
belong to one missing face, `r = 2`, `s = 1`) gives `1`, and a disk with a smooth outer boundary
and `h` smooth holes (Fig. 17.12: `s = h + 1`) gives `h`. -/
theorem numLogical_ofMap [Nonempty D] (hc : M.Connected) (R : Finset M.Vertex)
    (S : Finset M.Face) :
    ((ofMap M).code R S).toStabCode.numLogical = 2 * M.genus + (R.card - 1) + (S.card - 1) := by
  have hV : ∀ a : M.Vertex → F2, a ᵥ* incid (ofMap M).ends = 0 ↔ a = 0 ∨ a = 1 := by
    rw [incid_ofMap_ends]; exact M.vecMul_starCheck_eq_zero_iff hc
  have hF : ∀ a : M.Face → F2, a ᵥ* incid (ofMap M).sides = 0 ↔ a = 0 ∨ a = 1 := by
    rw [incid_ofMap_sides]; exact M.vecMul_faceCheck_eq_zero_iff hc
  have h := (ofMap M).numLogical_add R S hV hF
  have hχ := M.eulerChar_eq_two_sub_two_mul_genus hc
  rw [eulerChar] at hχ
  omega

/-- On a sphere every cycle bounds. -/
theorem acyclic_ofMap [Nonempty D] (hc : M.Connected) (hg : M.genus = 0) (z : M.Edge → F2)
    (hz : bd (ofMap M).ends z = 0) : ∃ a : M.Face → F2, a ᵥ* incid (ofMap M).sides = z := by
  have h0 : M.code.toStabCode.numLogical = 0 := by
    rw [M.numLogical_eq_two_mul_genus hc, hg]
  have hz' : z ∈ M.code.C_X.dual := by
    rw [mem_dual_C_X_iff, ← incid_ofMap_ends]; exact hz
  have := mem_C_Z_of_numLogical_eq_zero M.code h0 hz'
  rw [mem_C_Z_iff] at this
  obtain ⟨a, ha⟩ := this
  exact ⟨a, by rw [incid_ofMap_sides]; exact ha⟩

/-- **The exact distance of a planar code with holes** (§17.1.4, p. 335): for a genus-`0`
surface with rough boundaries `R` and smooth boundaries `S` (outer boundaries and holes alike),
the `Z` distance is the least length of a loop separating the smooth holes or of a path between
two distinct rough holes, and the `X` distance is the least length of a dual loop separating the
rough holes or of a dual path between two distinct smooth holes. -/
theorem distance_ofMap_genus_zero [Nonempty D] (hc : M.Connected) (hg : M.genus = 0)
    (R : Finset M.Vertex) (S : Finset M.Face) :
    ((ofMap M).code R S).zDistance =
      min (⨅ a : {a : M.Face → F2 // (∃ s ∈ S, a s = 1) ∧ ∃ s ∈ S, a s = 0},
          (hammingNorm (a.val ᵥ* incid (ofMap M).sides) : ℕ∞))
        (⨅ C : {C : Finset M.Edge // ∃ r₁ ∈ R, ∃ r₂ ∈ R, r₁ ≠ r₂ ∧
          IsPath (ofMap M).ends C r₁ r₂}, (C.val.card : ℕ∞)) ∧
    ((ofMap M).code R S).xDistance =
      min (⨅ b : {b : M.Vertex → F2 // (∃ r ∈ R, b r = 1) ∧ ∃ r ∈ R, b r = 0},
          (hammingNorm (b.val ᵥ* incid (ofMap M).ends) : ℕ∞))
        (⨅ C : {C : Finset M.Edge // ∃ s₁ ∈ S, ∃ s₂ ∈ S, s₁ ≠ s₂ ∧
          IsPath (ofMap M).sides C s₁ s₂}, (C.val.card : ℕ∞)) := by
  have hV : ∀ a : M.Vertex → F2, a ᵥ* incid (ofMap M).ends = 0 ↔ a = 0 ∨ a = 1 := by
    rw [incid_ofMap_ends]; exact M.vecMul_starCheck_eq_zero_iff hc
  have hF : ∀ a : M.Face → F2, a ᵥ* incid (ofMap M).sides = 0 ↔ a = 0 ∨ a = 1 := by
    rw [incid_ofMap_sides]; exact M.vecMul_faceCheck_eq_zero_iff hc
  refine ⟨(ofMap M).zDistance_eq_of_acyclic R S hF (acyclic_ofMap M hc hg),
    (ofMap M).xDistance_eq_of_acyclic R S hV ?_⟩
  have hg' : M.dual.genus = 0 := by rw [genus_dual, hg]
  exact acyclic_ofMap M.dual (connected_dual M hc) hg'

end Maps

/-! ### Example: the smallest patch of Fig. 17.11 -/

namespace Fig1711

/-- The smallest patch with rough top and bottom and smooth sides, with its rough boundaries
collapsed: interior vertices `0` and `1`, the top rough boundary `2` and the bottom one `3`.
Edge `0` joins the two interior vertices; edges `1, 2` dangle up and `3, 4` dangle down. -/
def ends : Fin 5 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)]

/-- Face `0` is the top partial face `Z ⊗ Z ⊗ Z`, face `1` the bottom one, and face `2` the
missing face outside the two smooth sides. -/
def sides : Fin 5 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (0, 2), (1, 2), (1, 2)]

/-- The patch as a cellulation of the sphere. -/
def cell : Cellulation (Fin 4) (Fin 5) (Fin 3) := ⟨ends, sides, by decide⟩

/-- The two rough boundaries. -/
def rough : Finset (Fin 4) := {2, 3}

/-- The smooth boundary: the two smooth sides are one missing face. -/
def smooth : Finset (Fin 3) := {2}

/-- The surface is connected: the only relations among the stars are trivial. -/
theorem stars_rel : ∀ a : Fin 4 → F2, a ᵥ* incid cell.ends = 0 ↔ a = 0 ∨ a = 1 := by decide

/-- The only relations among the faces are trivial. -/
theorem faces_rel : ∀ a : Fin 3 → F2, a ᵥ* incid cell.sides = 0 ↔ a = 0 ∨ a = 1 := by decide

/-- **Fig. 17.11: one logical qubit**, from `k + V + F = E + (r - 1) + (s - 1) + 2`. -/
theorem numLogical : (cell.code rough smooth).toStabCode.numLogical = 1 := by
  have h := cell.numLogical_add rough smooth stars_rel faces_rel
  simp only [Fintype.card_fin] at h
  have hr : rough.card = 2 := rfl
  have hs : smooth.card = 1 := rfl
  omega

/-- A `Z` error on a dangling edge gives a single defect, at the interior end. -/
theorem defects_dangling : cell.defects rough (Pi.single 1 1) = {0} :=
  cell.defects_single_of_rough rough (e := 1) rfl (by decide) (by decide)

/-- An `X` error on a dangling edge, next to the smooth boundary, gives a single dual defect,
on the partial face. -/
theorem dualDefects_dangling : cell.dual.defects smooth (Pi.single 1 1) = {0} :=
  cell.dualDefects_single_of_smooth smooth (e := 1) rfl (by decide) (by decide)

/-- The `Z` distance is `2`: the shortest path between the two rough boundaries. -/
theorem zDistance : (cell.code rough smooth).zDistance = 2 := by
  apply le_antisymm
  · have h1 : (![0, 1, 0, 1, 0] : Fin 5 → F2) ∈ (cell.code rough smooth).C_X.dual := by
      rw [Cellulation.mem_C_X_dual_iff]; decide
    have h2 : (![0, 1, 0, 1, 0] : Fin 5 → F2) ∉ (cell.code rough smooth).C_Z := by
      rw [Cellulation.mem_C_Z_iff]; decide
    have h3 : hammingNorm (![0, 1, 0, 1, 0] : Fin 5 → F2) = 2 := by decide
    exact iInf_le_of_le ⟨_, h1, h2⟩ (by rw [h3]; rfl)
  · refine CSSCode.le_zDistance_iff.2 fun z hz hw => ?_
    rw [Cellulation.mem_C_X_dual_iff] at hz
    rw [Cellulation.mem_C_Z_iff]
    revert z
    decide

/-- The `X` distance is `2`: the shortest dual loop separating the two rough boundaries. -/
theorem xDistance : (cell.code rough smooth).xDistance = 2 := by
  apply le_antisymm
  · have h1 : (![0, 1, 1, 0, 0] : Fin 5 → F2) ∈ (cell.code rough smooth).C_Z.dual := by
      rw [Cellulation.mem_C_Z_dual_iff]; decide
    have h2 : (![0, 1, 1, 0, 0] : Fin 5 → F2) ∉ (cell.code rough smooth).C_X := by
      rw [Cellulation.mem_C_X_iff]; decide
    have h3 : hammingNorm (![0, 1, 1, 0, 0] : Fin 5 → F2) = 2 := by decide
    exact iInf_le_of_le ⟨_, h1, h2⟩ (by rw [h3]; rfl)
  · refine CSSCode.le_xDistance_iff.2 fun x hx hw => ?_
    rw [Cellulation.mem_C_Z_dual_iff] at hx
    rw [Cellulation.mem_C_X_iff]
    revert x
    decide

/-- **The patch of Fig. 17.11 at its smallest size is a `[[5, 1, 2]]` code.** -/
theorem distance : (cell.code rough smooth).toStabCode.distance = 2 := by
  rw [CSSCode.distance_toStabCode, xDistance, zDistance, min_self]

end Fig1711

end BoundedSurface
