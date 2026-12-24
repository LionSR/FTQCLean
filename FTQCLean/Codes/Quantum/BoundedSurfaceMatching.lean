/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.EdmondsMatching
import FTQCLean.Codes.Quantum.BoundedSurfaceCodes
import FTQCLean.ForMathlib.Coding.Hamming

/-!
# Decoding a surface code with boundaries by maximum-weight matching

On a surface with boundaries (§17.2.1, pp. 336–337, Fig. 17.14) a primal defect may be matched to
another primal defect or to a nearest rough boundary. The book builds a graph with the `m`
defects and one virtual boundary node per defect, gives an edge between two defects the weight
`C` minus their distance and the edge from a defect to its virtual node the weight `C` minus
its distance to the nearest rough boundary, and states that a maximum-weight matching gives a
lowest-weight `Z` error with the measured defects. Dually for dual defects, `X` errors and
smooth boundaries. As printed, the graph does not give this reduction
(`Edmonds.book_boundary_graph_fails`); the virtual nodes must also be joined to each other at
distance `0` (`Edmonds.boundaryGraph`). This file proves the reduction on the corrected graph,
for `C` larger than every distance as in the book, and applies it to the surface codes of
`FTQCLean.Codes.Quantum.BoundedSurfaceCodes`.

Every edge `e` of the graph has a cost `w e ≥ 0` in an ordered field. Distances are measured by
chains: `BoundedSurface.chainDist ends w u v` is the least cost of a chain with boundary
`{u, v}`, and `BoundedSurface.roughDist ends w R u` the least distance from `u` to a vertex of `R`.
A pair with no joining chain, or a defect when there is no rough boundary, gets a distance one
larger than the cost of all edges, which no chain attains. For the errors of a surface code all
costs are `1` and distances count edges; the weighted form is the one needed for repeated noisy
syndrome measurements (§17.2.3, `FTQCLean.Codes.Quantum.SurfaceSpacetimeMatching`).

## Main results

* `Edmonds.isPerfect_of_isMaxWeight`, `Edmonds.boundary_maxWeight_minPairing_of_lt`: if `C`
  exceeds every distance, a maximum-weight matching of the corrected boundary graph is perfect
  and induces a pairing of the defects of least cost.
* `BoundedSurface.chainCost`, `BoundedSurface.minWeight`, `BoundedSurface.chainDist`,
  `BoundedSurface.roughDist`: the distances of §17.2.1; `BoundedSurface.routePairing`: the chain
  of a pairing, with `BoundedSurface.chainCost_routePairing_le`.
* `BoundedSurface.Cellulation.exists_pairing_cost_le`: every error pairs up its defects, with
  each other or with the rough boundaries, at a total distance at most its cost.
* `BoundedSurface.Cellulation.defects_routePairing`: a pairing costing at most as much as all
  edges routes to a chain with exactly the given defects.
* `BoundedSurface.Cellulation.decode_weighted_via_boundary_maxWeight`: **decoding by
  maximum-weight matching** gives a chain with the measured defects and least cost among all such
  chains; `decode_via_boundary_maxWeight` for unit costs (least Hamming weight),
  `decode_via_boundary_maxWeight_card` with `C = |E| + 2`, `chainCost_routePairing_pull`,
  `add_mem_C_X_dual_of_defects_eq`, and `decode_dual_via_boundary_maxWeight` for `X` errors and
  smooth boundaries.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.1 (Fig. 17.14).
-/

open Finset Matrix Edmonds
open SurfaceCode.CombinatorialMap (indicator hammingNorm_indicator)

namespace Edmonds

section BoundaryPerfect

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Two distinct defects are joined in the corrected boundary graph. -/
theorem inl_mem_boundaryGraph {a b : D} (h : a ≠ b) :
    s(Sum.inl a, Sum.inl b) ∈ (boundaryGraph : Finset (Sym2 (D ⊕ D))) :=
  mem_union_left _ (mem_union_left _ (mem_image.mpr
    ⟨s(a, b), mem_filter.mpr ⟨mem_univ _, by simpa using h⟩, rfl⟩))

/-- Two distinct virtual boundary nodes are joined in the corrected boundary graph. -/
theorem inr_mem_boundaryGraph {a b : D} (h : a ≠ b) :
    s(Sum.inr a, Sum.inr b) ∈ (boundaryGraph : Finset (Sym2 (D ⊕ D))) :=
  mem_union_left _ (mem_union_right _ (mem_image.mpr
    ⟨s(a, b), mem_filter.mpr ⟨mem_univ _, by simpa using h⟩, rfl⟩))

/-- Each defect is joined to its own virtual boundary node. -/
theorem twin_mem_boundaryGraph (a : D) :
    twin a ∈ (boundaryGraph : Finset (Sym2 (D ⊕ D))) :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ _))

/-- An edge of the corrected boundary graph at the virtual node of `a` joins it to the defect `a`
or to another virtual node. -/
theorem eq_of_inr_mem_boundaryGraph {e : Sym2 (D ⊕ D)} (he : e ∈ boundaryGraph) {a : D}
    (ha : Sum.inr a ∈ e) : e = twin a ∨ ∃ c, c ≠ a ∧ e = s(Sum.inr a, Sum.inr c) := by
  simp only [boundaryGraph, mem_union, mem_image] at he
  rcases he with (⟨e₀, -, rfl⟩ | ⟨e₀, he₀, rfl⟩) | ⟨u, -, rfl⟩
  · exact absurd ha inr_notMem_map_inl
  · induction e₀ using Sym2.ind with
    | mk x y =>
      have hxy : x ≠ y := by simpa using (mem_filter.mp he₀).2
      rw [Sym2.map_mk] at ha ⊢
      rcases Sym2.mem_iff.mp ha with h | h
      · cases Sum.inr_injective h
        exact .inr ⟨y, hxy.symm, rfl⟩
      · cases Sum.inr_injective h
        exact .inr ⟨x, hxy, Sym2.eq_swap⟩
  · rcases mem_twin.mp ha with h | h
    · cases h
    · cases Sum.inr_injective h
      exact .inl rfl

/-- A vertex of an edge `f` of a matching is not covered once `f` is removed. -/
theorem notMem_cover_erase {M : Finset (Sym2 (D ⊕ D))} (hM : IsMatching boundaryGraph M)
    {f : Sym2 (D ⊕ D)} (hf : f ∈ M) {x : D ⊕ D} (hx : x ∈ f) : x ∉ cover (M.erase f) := by
  intro h
  obtain ⟨g, hg, hxg⟩ := mem_cover.mp h
  exact (mem_erase.mp hg).1 (hM.disjoint g (mem_erase.mp hg).2 f hf x hxg hx)

/-- The exchange step: if `inl a` and `inr b` are unmatched with `a ≠ b`, and `inr a` is
matched to `inr c`, then replacing `s(inr a, inr c)` by `twin a` and `s(inr c, inr b)` gives
a matching. -/
theorem isMatching_exchange {M : Finset (Sym2 (D ⊕ D))} (hM : IsMatching boundaryGraph M)
    {a b c : D} (hab : a ≠ b) (hca : c ≠ a) (ha : Sum.inl a ∉ cover M)
    (hb : Sum.inr b ∉ cover M) (hf : s(Sum.inr a, Sum.inr c) ∈ M) :
    c ≠ b ∧ s(Sum.inr c, Sum.inr b) ∉ M.erase s(Sum.inr a, Sum.inr c) ∧
      twin a ∉ insert s(Sum.inr c, Sum.inr b) (M.erase s(Sum.inr a, Sum.inr c)) ∧
      IsMatching boundaryGraph
        (insert (twin a) (insert s(Sum.inr c, Sum.inr b) (M.erase s(Sum.inr a, Sum.inr c)))) := by
  set f : Sym2 (D ⊕ D) := s(Sum.inr a, Sum.inr c)
  have hcb : c ≠ b := by
    rintro rfl
    exact hb (mem_cover.mpr ⟨f, hf, Sym2.mem_mk_right _ _⟩)
  have hE : IsMatching boundaryGraph (M.erase f) := hM.mono (erase_subset _ _)
  have hcov : cover (M.erase f) ⊆ cover M := fun x hx => by
    obtain ⟨g, hg, hxg⟩ := mem_cover.mp hx
    exact mem_cover.mpr ⟨g, mem_of_mem_erase hg, hxg⟩
  have hc' : Sum.inr c ∉ cover (M.erase f) := notMem_cover_erase hM hf (Sym2.mem_mk_right _ _)
  have ha' : Sum.inr a ∉ cover (M.erase f) := notMem_cover_erase hM hf (Sym2.mem_mk_left _ _)
  have hM1 := hE.insert hc' (fun h => hb (hcov h)) (inr_mem_boundaryGraph hcb)
  have hcov1 : Sum.inl a ∉ cover (insert s(Sum.inr c, Sum.inr b) (M.erase f)) ∧
      Sum.inr a ∉ cover (insert s(Sum.inr c, Sum.inr b) (M.erase f)) := by
    rw [cover_insert]
    simp only [mem_insert, reduceCtorEq, Sum.inr.injEq, false_or, not_or]
    exact ⟨fun h => ha (hcov h), hca.symm, hab, ha'⟩
  refine ⟨hcb, fun h => hb (hcov (mem_cover.mpr ⟨_, h, Sym2.mem_mk_right _ _⟩)), fun h =>
    hcov1.1 (mem_cover.mpr ⟨_, h, Sym2.mem_mk_left _ _⟩), ?_⟩
  exact hM1.insert hcov1.1 hcov1.2 (twin_mem_boundaryGraph a)

/-- If `C` exceeds every distance and every distance to the boundary, a maximum-weight
matching of the corrected boundary graph with weights `C - d` is perfect. -/
theorem isPerfect_of_isMaxWeight {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {dist : Sym2 D → 𝕜} {bdist : D → 𝕜} {C : 𝕜}
    (hb : ∀ u, 0 ≤ bdist u) (hdC : ∀ e, dist e < C) (hbC : ∀ u, bdist u < C)
    {M : Finset (Sym2 (D ⊕ D))}
    (hM : IsMaxWeight boundaryGraph (fun e => C - boundaryCost dist bdist e) M) :
    IsPerfect boundaryGraph M := by
  refine ⟨hM.1, ?_⟩
  by_contra hfull
  set w : Sym2 (D ⊕ D) → 𝕜 := fun e => C - boundaryCost dist bdist e with hw
  have gain : ∀ x y, x ∉ cover M → y ∉ cover M → s(x, y) ∈ boundaryGraph →
      0 < w s(x, y) → False := by
    intro x y hx hy hxy hpos
    have hnot : s(x, y) ∉ M := fun h => hx (mem_cover.mpr ⟨_, h, Sym2.mem_mk_left _ _⟩)
    have := hM.2 _ (hM.1.insert hx hy hxy)
    rw [weight, weight, sum_insert hnot] at this
    linarith
  have hC0 : ∀ u : D, 0 < C := fun u => (hb u).trans_lt (hbC u)
  have hpar : (univ \ cover M).card + 2 * M.card = 2 * Fintype.card D := by
    have h1 := card_cover boundaryGraph_loopless hM.1
    have h2 := card_le_univ (cover M)
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_sum]
    rw [Fintype.card_sum] at h2
    omega
  obtain ⟨x, hx⟩ := not_forall.mp (fun h => hfull (eq_univ_of_forall h))
  have htwo : 1 < (univ \ cover M).card := by
    have : 0 < (univ \ cover M).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp htwo
  have hx := (mem_sdiff.mp hx).2
  have hy := (mem_sdiff.mp hy).2
  -- the mixed case, with `inl a` and `inr b` unmatched
  have mixed : ∀ a b : D, Sum.inl a ∉ cover M → Sum.inr b ∉ cover M → False := by
    intro a b ha hb
    by_cases hab : a = b
    · subst hab
      exact gain _ _ ha hb (twin_mem_boundaryGraph a) (by
        simp only [hw, sub_pos]; exact hbC a)
    by_cases hra : Sum.inr a ∈ cover M
    · obtain ⟨f, hf, haf⟩ := mem_cover.mp hra
      rcases eq_of_inr_mem_boundaryGraph (hM.1.subset hf) haf with rfl | ⟨c, hca, rfl⟩
      · exact ha (mem_cover.mpr ⟨_, hf, Sym2.mem_mk_left _ _⟩)
      obtain ⟨hcb, hn1, hn2, hN⟩ := isMatching_exchange hM.1 hab hca ha hb hf
      have := hM.2 _ hN
      rw [weight, sum_insert hn2, sum_insert hn1, weight,
        ← add_sum_erase _ _ hf] at this
      have e1 : boundaryCost dist bdist s(Sum.inr a, Sum.inr c) = 0 := rfl
      have e2 : boundaryCost dist bdist s(Sum.inr c, Sum.inr b) = 0 := rfl
      simp only [hw, e1, e2, boundaryCost_twin] at this
      linarith [hbC a]
    · exact gain _ _ hra hb (inr_mem_boundaryGraph hab) (by
        have : boundaryCost dist bdist s(Sum.inr a, Sum.inr b) = 0 := rfl
        simp only [hw, this, sub_zero]
        exact hC0 a)
  rcases x with a | a <;> rcases y with b | b
  · have hab : a ≠ b := fun h => hxy (h ▸ rfl)
    exact gain _ _ hx hy (inl_mem_boundaryGraph hab) (by
      have : boundaryCost dist bdist s(Sum.inl a, Sum.inl b) = dist s(a, b) := rfl
      simp only [hw, this, sub_pos]
      exact hdC _)
  · exact mixed a b hx hy
  · exact mixed b a hy hx
  · have hab : a ≠ b := fun h => hxy (h ▸ rfl)
    exact gain _ _ hx hy (inr_mem_boundaryGraph hab) (by
      have : boundaryCost dist bdist s(Sum.inr a, Sum.inr b) = 0 := rfl
      simp only [hw, this, sub_zero]
      exact hC0 a)

/-- **The reduction with boundaries of §17.2.1, with the book's constant.** Let every distance
between two defects and every distance from a defect to the boundary be nonnegative and
smaller than `C`. On the corrected boundary graph with weights `C - d`, every maximum-weight
matching induces a pairing of the defects of least pairing cost (distances of paired defects
plus distances of the unpaired defects to the boundary). -/
theorem boundary_maxWeight_minPairing_of_lt {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {dist : Sym2 D → 𝕜} {bdist : D → 𝕜} {C : 𝕜}
    (hd : ∀ e, 0 ≤ dist e) (hb : ∀ u, 0 ≤ bdist u)
    (hdC : ∀ e, dist e < C) (hbC : ∀ u, bdist u < C) {M : Finset (Sym2 (D ⊕ D))}
    (hM : IsMaxWeight boundaryGraph (fun e => C - boundaryCost dist bdist e) M)
    (P : Finset (Sym2 D)) (hP : IsMatching completeEdges P) :
    pairingCost dist bdist (pullPairing M) ≤ pairingCost dist bdist P := by
  have hMP := isPerfect_of_isMaxWeight hb hdC hbC hM
  have hcard : ∀ {N : Finset (Sym2 (D ⊕ D))}, IsPerfect boundaryGraph N →
      N.card = Fintype.card D := by
    intro N hN
    have := (cover_eq_univ_iff (V := D ⊕ D) boundaryGraph_loopless hN.1).mp hN.2
    rw [Fintype.card_sum] at this
    omega
  have hLP := liftPairing_isPerfect hP
  have h := hM.2 _ hLP.1
  rw [weight_sub, weight_sub, hcard hMP, hcard hLP, weight_liftPairing] at h
  have := pairingCost_pull_le hd hb hMP
  linarith

end BoundaryPerfect

end Edmonds

namespace BoundedSurface

section Distance

variable {V E 𝕜 : Type*} [DecidableEq V] [Fintype E] [Field 𝕜] [LinearOrder 𝕜]

/-- The total cost of the edges of a chain `c`, the edge `e` costing `w e`. -/
def chainCost (w : E → 𝕜) (c : E → F2) : 𝕜 := ∑ e, if c e = 0 then 0 else w e

omit [LinearOrder 𝕜] in
@[simp] theorem chainCost_zero (w : E → 𝕜) : chainCost w 0 = 0 := by simp [chainCost]

omit [LinearOrder 𝕜] in
/-- With unit costs, the cost of a chain is its number of edges. -/
theorem chainCost_one (c : E → F2) : chainCost (1 : E → 𝕜) c = hammingNorm c := by
  rw [chainCost, hammingNorm, card_filter, Nat.cast_sum]
  exact sum_congr rfl fun e _ => by by_cases h : c e = 0 <;> simp [h]

variable (ends : E → V × V) (w : E → 𝕜)

/-- The boundary `{u, v}` does not depend on the order of `u` and `v`. -/
theorem mark_comm (u v : V) : EndpointPairing.mark u v = EndpointPairing.mark v u :=
  add_comm _ _

/-- If some chain has boundary `s`, one of them has the least cost. -/
theorem exists_chainCost_min {s : V → F2} (h : ∃ c : E → F2, bd ends c = s) :
    ∃ c : E → F2, bd ends c = s ∧ ∀ c' : E → F2, bd ends c' = s →
      chainCost w c ≤ chainCost w c' :=
  Set.exists_min_image {c | bd ends c = s} (chainCost w) (Set.toFinite _) h

open Classical in
/-- A chain of least cost with boundary `s`, or `0` if there is none. -/
noncomputable def minChain (s : V → F2) : E → F2 :=
  if h : ∃ c : E → F2, bd ends c = s then (exists_chainCost_min ends w h).choose else 0

open Classical in
/-- The least cost of a chain with boundary `s`, or one more than the cost of all edges if there
is none. -/
noncomputable def minWeight (s : V → F2) : 𝕜 :=
  if ∃ c : E → F2, bd ends c = s then chainCost w (minChain ends w s) else ∑ e, w e + 1

/-- If some chain has boundary `s`, `minChain` has boundary `s` and cost `minWeight`. -/
theorem minChain_spec {s : V → F2} (h : ∃ c : E → F2, bd ends c = s) :
    bd ends (minChain ends w s) = s ∧ chainCost w (minChain ends w s) = minWeight ends w s := by
  classical
  rw [minWeight, ite_eq_left h, minChain, dite_eq_left h]
  exact ⟨(exists_chainCost_min ends w h).choose_spec.1, rfl⟩

/-- `minWeight` is at most the cost of any chain with the given boundary. -/
theorem minWeight_le {s : V → F2} {c : E → F2} (hc : bd ends c = s) :
    minWeight ends w s ≤ chainCost w c := by
  classical
  have h : ∃ c : E → F2, bd ends c = s := ⟨c, hc⟩
  rw [minWeight, ite_eq_left h, minChain, dite_eq_left h]
  exact (exists_chainCost_min ends w h).choose_spec.2 c hc

/-- The distance `d(u, v)` of §17.2.1 and §17.2.3: the least cost of a chain joining `u` and `v`,
or one more than the cost of all edges if none exists. -/
noncomputable def chainDist (u v : V) : 𝕜 := minWeight ends w (EndpointPairing.mark u v)

/-- The distance `d(u, v)` is symmetric. -/
theorem chainDist_comm (u v : V) : chainDist ends w u v = chainDist ends w v u := by
  rw [chainDist, chainDist, mark_comm]

open Classical in
/-- The distance from `u` to the rough boundaries `R`: the least `chainDist ends w u r` over
`r ∈ R`, or one more than the cost of all edges if `R` is empty. -/
noncomputable def roughDist (R : Finset V) (u : V) : 𝕜 :=
  if h : R.Nonempty then R.inf' h (chainDist ends w u) else ∑ e, w e + 1

open Classical in
/-- A vertex of `R` closest to `u` (or `u` itself if `R` is empty). -/
noncomputable def nearestRough (R : Finset V) (u : V) : V :=
  if h : R.Nonempty then (R.exists_min_image (chainDist ends w u) h).choose else u

/-- A nearest rough boundary lies in `R`. -/
theorem nearestRough_mem {R : Finset V} (h : R.Nonempty) (u : V) :
    nearestRough ends w R u ∈ R := by
  classical
  rw [nearestRough, dite_eq_left h]
  exact (R.exists_min_image (chainDist ends w u) h).choose_spec.1

/-- The distance to a nearest rough boundary is the distance to the rough boundaries. -/
theorem chainDist_nearestRough {R : Finset V} (h : R.Nonempty) (u : V) :
    chainDist ends w u (nearestRough ends w R u) = roughDist ends w R u := by
  classical
  have hs := (R.exists_min_image (chainDist ends w u) h).choose_spec
  rw [nearestRough, roughDist, dite_eq_left h, dite_eq_left h]
  exact le_antisymm (le_inf' _ _ hs.2) (inf'_le _ hs.1)

/-- The distance to the rough boundaries is at most the distance to any of them. -/
theorem roughDist_le {R : Finset V} {u r : V} (hr : r ∈ R) :
    roughDist ends w R u ≤ chainDist ends w u r := by
  classical
  rw [roughDist, dite_eq_left ⟨r, hr⟩]
  exact inf'_le _ hr

section Nonneg

variable [IsStrictOrderedRing 𝕜]

/-- If `minWeight` is at most the cost of all edges, some chain has boundary `s`. -/
theorem exists_bd_eq_of_minWeight_le {s : V → F2} (h : minWeight ends w s ≤ ∑ e, w e) :
    ∃ c : E → F2, bd ends c = s := by
  classical
  by_contra hn
  rw [minWeight, ite_eq_right hn] at h
  linarith

/-- If `minWeight` is at most the cost of all edges, the chain `minChain` has boundary `s`. -/
theorem bd_minChain {s : V → F2} (h : minWeight ends w s ≤ ∑ e, w e) :
    bd ends (minChain ends w s) = s :=
  (minChain_spec ends w (exists_bd_eq_of_minWeight_le ends w h)).1

/-- A distance to the rough boundaries of at most the cost of all edges forces a rough boundary
to exist. -/
theorem nonempty_of_roughDist_le {R : Finset V} {u : V}
    (h : roughDist ends w R u ≤ ∑ e, w e) : R.Nonempty := by
  classical
  by_contra hn
  rw [roughDist, dite_eq_right hn] at h
  linarith

variable {w} (hw : ∀ e, 0 ≤ w e)
include hw

/-- The cost of a chain is at most the cost of all edges. -/
theorem chainCost_le (c : E → F2) : chainCost w c ≤ ∑ e, w e :=
  sum_le_sum fun e _ => by split_ifs; exacts [hw e, le_rfl]

theorem chainCost_nonneg (c : E → F2) : 0 ≤ chainCost w c :=
  sum_nonneg fun e _ => by split_ifs; exacts [le_rfl, hw e]

/-- The cost of a sum of two chains is at most the sum of their costs. -/
theorem chainCost_add_le (c d : E → F2) :
    chainCost w (c + d) ≤ chainCost w c + chainCost w d := by
  rw [chainCost, chainCost, chainCost, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have := hw e
  by_cases hc : c e = 0 <;> by_cases hd : d e = 0 <;> simp only [Pi.add_apply, hc, hd] <;>
    split_ifs <;> simp_all

/-- `minWeight` is at most one more than the cost of all edges. -/
theorem minWeight_le_sum_add_one (s : V → F2) : minWeight ends w s ≤ ∑ e, w e + 1 := by
  by_cases h : ∃ c : E → F2, bd ends c = s
  · obtain ⟨c, hc⟩ := h
    exact (minWeight_le ends w hc).trans ((chainCost_le hw c).trans (le_add_of_nonneg_right
      zero_le_one))
  · classical
    rw [minWeight, ite_eq_right h]

theorem minWeight_nonneg (s : V → F2) : 0 ≤ minWeight ends w s := by
  classical
  rw [minWeight]
  split_ifs
  · exact chainCost_nonneg hw _
  · exact add_nonneg (sum_nonneg fun e _ => hw e) zero_le_one

/-- The chain `minChain` costs at most `minWeight`. -/
theorem chainCost_minChain_le (s : V → F2) :
    chainCost w (minChain ends w s) ≤ minWeight ends w s := by
  by_cases h : ∃ c : E → F2, bd ends c = s
  · exact (minChain_spec ends w h).2.le
  · classical
    rw [minChain, dite_eq_right h, chainCost_zero]
    exact minWeight_nonneg ends hw s

/-- Every distance is at most one more than the cost of all edges. -/
theorem chainDist_le_sum_add_one (u v : V) : chainDist ends w u v ≤ ∑ e, w e + 1 :=
  minWeight_le_sum_add_one ends hw _

/-- The distance to the rough boundaries is at most one more than the cost of all edges. -/
theorem roughDist_le_sum_add_one (R : Finset V) (u : V) :
    roughDist ends w R u ≤ ∑ e, w e + 1 := by
  by_cases h : R.Nonempty
  · exact (roughDist_le ends w (nearestRough_mem ends w h u)).trans
      (chainDist_le_sum_add_one ends hw _ _)
  · classical
    rw [roughDist, dite_eq_right h]

theorem roughDist_nonneg (R : Finset V) (u : V) : 0 ≤ roughDist ends w R u := by
  by_cases h : R.Nonempty
  · rw [← chainDist_nearestRough ends w h]
    exact minWeight_nonneg ends hw _
  · classical
    rw [roughDist, dite_eq_right h]
    exact add_nonneg (sum_nonneg fun e _ => hw e) zero_le_one

/-- The cheapest chain to a nearest rough boundary costs at most the distance to the rough
boundaries. -/
theorem chainCost_minChain_nearestRough_le (R : Finset V) (u : V) :
    chainCost w (minChain ends w (EndpointPairing.mark u (nearestRough ends w R u))) ≤
      roughDist ends w R u := by
  by_cases h : R.Nonempty
  · rw [← chainDist_nearestRough ends w h]
    exact chainCost_minChain_le ends hw _
  · classical
    rw [nearestRough, dite_eq_right h, EndpointPairing.mark, F2.vec_add_self]
    refine (chainCost_minChain_le ends hw 0).trans
      ((minWeight_le ends w (c := 0) (by simp)).trans ?_)
    rw [chainCost_zero]
    exact roughDist_nonneg ends hw R u

end Nonneg

end Distance

section Route

variable {V E 𝕜 : Type*} [DecidableEq V] [Fintype E] [Field 𝕜] [LinearOrder 𝕜]
  (ends : E → V × V) (w : E → 𝕜)

/-- The distance between two defects of the defect set `D`, on unordered pairs. -/
noncomputable def defectDist (D : Finset V) : Sym2 {v // v ∈ D} → 𝕜 :=
  Sym2.lift ⟨fun a b => chainDist ends w a.val b.val, fun _ _ => chainDist_comm ends w _ _⟩

/-- The distance of the pair `s(a, b)` is `d(a, b)`. -/
@[simp] theorem defectDist_mk (D : Finset V) (a b : {v // v ∈ D}) :
    defectDist ends w D s(a, b) = chainDist ends w a.val b.val := rfl

/-- The distance from a defect of `D` to the rough boundaries `R`. -/
noncomputable def defectRoughDist (R D : Finset V) (a : {v // v ∈ D}) : 𝕜 :=
  roughDist ends w R a.val

/-- A cheapest chain joining the two defects of a pair. -/
noncomputable def pairChain (D : Finset V) : Sym2 {v // v ∈ D} → E → F2 :=
  Sym2.lift ⟨fun a b => minChain ends w (EndpointPairing.mark a.val b.val), fun a b => by
    dsimp only; rw [mark_comm]⟩

/-- The chain of the pair `s(a, b)` is a cheapest chain with boundary `{a, b}`. -/
@[simp] theorem pairChain_mk (D : Finset V) (a b : {v // v ∈ D}) :
    pairChain ends w D s(a, b) = minChain ends w (EndpointPairing.mark a.val b.val) := rfl

/-- **The chain of a pairing.** The sum of a cheapest chain joining the two defects of each
pair of `P`, and of a cheapest chain from each defect not covered by `P` to a nearest rough
boundary. -/
noncomputable def routePairing (R D : Finset V) (P : Finset (Sym2 {v // v ∈ D})) : E → F2 :=
  ∑ e ∈ P, pairChain ends w D e +
    ∑ a ∈ univ \ cover P,
      minChain ends w (EndpointPairing.mark a.val (nearestRough ends w R a.val))

variable [IsStrictOrderedRing 𝕜] {w} (hw : ∀ e, 0 ≤ w e)
include hw

/-- Distances between defects are nonnegative. -/
theorem defectDist_nonneg (D : Finset V) (e : Sym2 {v // v ∈ D}) : 0 ≤ defectDist ends w D e := by
  induction e using Sym2.ind with
  | mk a b => exact minWeight_nonneg ends hw _

/-- Distances from defects to the rough boundaries are nonnegative. -/
theorem defectRoughDist_nonneg (R D : Finset V) (a : {v // v ∈ D}) :
    0 ≤ defectRoughDist ends w R D a :=
  roughDist_nonneg ends hw R _

/-- The chain of a pair costs at most the distance of the pair. -/
theorem chainCost_pairChain_le (D : Finset V) (e : Sym2 {v // v ∈ D}) :
    chainCost w (pairChain ends w D e) ≤ defectDist ends w D e := by
  induction e using Sym2.ind with
  | mk a b => exact chainCost_minChain_le ends hw _

/-- The cost of a sum of chains is at most the sum of their costs. -/
theorem chainCost_sum_le {ι : Type*} (s : Finset ι) (f : ι → E → F2) :
    chainCost w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, chainCost w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (chainCost_add_le hw _ _).trans (add_le_add_right ih _)

/-- The chain of a pairing costs at most the pairing cost. -/
theorem chainCost_routePairing_le (R D : Finset V) (P : Finset (Sym2 {v // v ∈ D})) :
    chainCost w (routePairing ends w R D P) ≤
      pairingCost (defectDist ends w D) (defectRoughDist ends w R D) P := by
  rw [routePairing, pairingCost, weight]
  refine (chainCost_add_le hw _ _).trans (add_le_add ?_ ?_)
  · exact (chainCost_sum_le hw _ _).trans
      (sum_le_sum fun e _ => chainCost_pairChain_le ends hw D e)
  · exact (chainCost_sum_le hw _ _).trans
      (sum_le_sum fun a _ => chainCost_minChain_nearestRough_le ends hw R a.val)

end Route

section Restrict

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A matching of the complete graph on `V` whose vertices lie in `D` is the image of a
matching of the complete graph on `D`, with the same covered vertices. -/
theorem exists_subtype_matching {D : Finset V} {P : Finset (Sym2 V)}
    (hP : IsMatching completeEdges P) (hPD : cover P ⊆ D) :
    ∃ Q : Finset (Sym2 {v // v ∈ D}), IsMatching completeEdges Q ∧
      Q.image (Sym2.map Subtype.val) = P ∧ ∀ a, a ∈ cover Q ↔ a.val ∈ cover P := by
  have hinj : Function.Injective (Sym2.map (Subtype.val : {v // v ∈ D} → V)) :=
    Sym2.map.injective Subtype.val_injective
  set Q : Finset (Sym2 {v // v ∈ D}) := univ.filter fun e => e.map Subtype.val ∈ P
  have himage : Q.image (Sym2.map Subtype.val) = P := by
    ext e
    constructor
    · rintro he
      obtain ⟨e', he', rfl⟩ := mem_image.mp he
      exact (mem_filter.mp he').2
    · intro he
      induction e using Sym2.ind with
      | mk x y =>
        have hx := hPD (mem_cover.mpr ⟨_, he, Sym2.mem_mk_left _ _⟩)
        have hy := hPD (mem_cover.mpr ⟨_, he, Sym2.mem_mk_right _ _⟩)
        exact mem_image.mpr
          ⟨s(⟨x, hx⟩, ⟨y, hy⟩), mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
  refine ⟨Q, ⟨fun e he => ?_, fun e he f hf a hae haf => ?_⟩, himage, fun a => ?_⟩
  · have h := hP.subset (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have h' := (mem_filter.mp h).2
    rwa [Sym2.isDiag_map Subtype.val_injective] at h'
  · exact hinj (hP.disjoint _ (mem_filter.mp he).2 _ (mem_filter.mp hf).2 a.val
      (Sym2.mem_map.mpr ⟨a, hae, rfl⟩) (Sym2.mem_map.mpr ⟨a, haf, rfl⟩))
  · constructor
    · intro h
      obtain ⟨e, he, hae⟩ := mem_cover.mp h
      exact mem_cover.mpr ⟨_, (mem_filter.mp he).2, Sym2.mem_map.mpr ⟨a, hae, rfl⟩⟩
    · intro h
      obtain ⟨f, hf, haf⟩ := mem_cover.mp h
      rw [← himage] at hf
      obtain ⟨e, he, rfl⟩ := mem_image.mp hf
      obtain ⟨b, hb, hba⟩ := Sym2.mem_map.mp haf
      exact mem_cover.mpr ⟨e, he, Subtype.ext hba ▸ hb⟩

end Restrict

/-- The distance `chainDist` on unordered pairs of vertices. -/
noncomputable def vertexDist {V E 𝕜 : Type*} [DecidableEq V] [Fintype E] [Field 𝕜]
    [LinearOrder 𝕜] (ends : E → V × V) (w : E → 𝕜) : Sym2 V → 𝕜 :=
  Sym2.lift ⟨chainDist ends w, chainDist_comm ends w⟩

/-- A binary vector is the indicator of its support. -/
theorem eq_indicator_support {E : Type*} [Fintype E] [DecidableEq E] (z : E → F2) :
    z = indicator (univ.filter fun e => z e ≠ 0) := by
  funext e
  rcases F2.eq_zero_or_eq_one (z e) with h | h <;> simp [indicator, h]

/-- For `C ⊆ T`, the indicators of `T` and `C` add up to the indicator of `T \ C`. -/
theorem indicator_add_indicator_of_subset {E : Type*} [DecidableEq E] {C T : Finset E}
    (h : C ⊆ T) : indicator T + indicator C = indicator (T \ C) := by
  funext e
  by_cases hC : e ∈ C
  · simp [indicator, hC, h hC, F2.add_self]
  · by_cases hT : e ∈ T <;> simp [indicator, hC, hT]

/-- Removing from a chain `z` some of its edges `C` lowers its cost by the cost of `C`. -/
theorem chainCost_add_indicator {E 𝕜 : Type*} [Fintype E] [DecidableEq E] [Field 𝕜] (w : E → 𝕜)
    {z : E → F2} {C : Finset E} (h : ∀ e ∈ C, z e ≠ 0) :
    chainCost w (z + indicator C) + chainCost w (indicator C) = chainCost w z := by
  rw [chainCost, chainCost, chainCost, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases hC : e ∈ C
  · simp [indicator, hC, F2.eq_one_of_ne_zero (h e hC), F2.add_self]
  · simp [indicator, hC]

namespace Cellulation

variable {V E F : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq F]
  {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (K : Cellulation V E F)
  {R : Finset V} {w : E → 𝕜}

/-- A chain joining two defects `u ≠ v` off the rough boundaries removes both defects. -/
theorem defects_add_of_bd_eq_mark_of_mem (z c : E → F2) {u v : V} (huv : u ≠ v)
    (hu : u ∈ K.defects R z) (hv : v ∈ K.defects R z)
    (hc : bd K.ends c = EndpointPairing.mark u v) :
    K.defects R (z + c) = K.defects R z \ {u, v} := by
  have hu1 := F2.eq_one_of_ne_zero ((K.mem_defects R).1 hu).2
  have hv1 := F2.eq_one_of_ne_zero ((K.mem_defects R).1 hv).2
  ext w
  rw [mem_sdiff, mem_defects, mem_defects, bd, mulVec_add, ← bd, ← bd, hc, Pi.add_apply,
    mem_insert, mem_singleton]
  by_cases hwu : w = u
  · subst hwu
    simp [EndpointPairing.mark, huv, hu1, F2.add_self]
  · by_cases hwv : w = v
    · subst hwv
      simp [EndpointPairing.mark, Ne.symm huv, hv1, F2.add_self]
    · simp [EndpointPairing.mark, hwu, hwv]

/-- **Every error pairs up its defects** (§17.2.1, on vertices). For every chain `z` there is
a matching `P` of the complete graph on the vertices, covering only defects of `z`, such that
the distances of the pairs of `P` plus the distances of the other defects to the rough
boundaries add up to at most the cost of `z`. -/
theorem exists_vertexPairing (hw : ∀ e, 0 ≤ w e) (z : E → F2) :
    ∃ P : Finset (Sym2 V), IsMatching completeEdges P ∧ cover P ⊆ K.defects R z ∧
      ∑ e ∈ P, vertexDist K.ends w e + ∑ u ∈ K.defects R z \ cover P, roughDist K.ends w R u ≤
        chainCost w z := by
  suffices h : ∀ n, ∀ z : E → F2, hammingNorm z = n → ∃ P : Finset (Sym2 V),
      IsMatching completeEdges P ∧ cover P ⊆ K.defects R z ∧
      ∑ e ∈ P, vertexDist K.ends w e + ∑ u ∈ K.defects R z \ cover P, roughDist K.ends w R u ≤
        chainCost w z from h _ z rfl
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z hzn
  by_cases hD : K.defects R z = ∅
  · exact ⟨∅, IsMatching.empty _, by simp [cover], by simpa [hD] using chainCost_nonneg hw z⟩
  obtain ⟨u, hu⟩ := ne_empty_iff_nonempty.mp hD
  have hu' := (K.mem_defects R).1 hu
  set T := univ.filter fun e => z e ≠ 0 with hT
  have hzT : z = indicator T := eq_indicator_support z
  have hTn : T.card = n := hzn
  have hbd : bd K.ends z = ∑ e ∈ T, LabelledCycles.edgeMark K.ends e := by
    conv_lhs => rw [hzT]
    exact bd_indicator K.ends T
  obtain ⟨v, hvu, hv, C, hCT, hC⟩ := exists_isPath K.ends T u (hbd ▸ hu'.2)
  rw [← hbd] at hv
  have hCpos : 1 ≤ C.card := by
    obtain ⟨p, -, hp⟩ := card_of_isPath K.ends hC
    rcases Nat.eq_zero_or_pos p.length with h | h
    · exact absurd (p.eq_of_length_eq_zero h) (Ne.symm hvu)
    · omega
  have hCle : C.card ≤ T.card := card_le_card hCT
  have hz'eq : z + indicator C = indicator (T \ C) := by
    conv_lhs => rw [hzT]
    exact indicator_add_indicator_of_subset hCT
  have hz'n : hammingNorm (z + indicator C) = T.card - C.card := by
    rw [hz'eq, hammingNorm_indicator, card_sdiff_of_subset hCT]
  have hbdC : bd K.ends (indicator C) = EndpointPairing.mark u v := bd_indicator_of_isPath K.ends hC
  have hdist : chainDist K.ends w u v ≤ chainCost w (indicator C) := minWeight_le K.ends w hbdC
  have hcost : chainCost w (z + indicator C) + chainCost w (indicator C) = chainCost w z :=
    chainCost_add_indicator w fun e he => (mem_filter.mp (hCT he)).2
  obtain ⟨P', hP', hcov', hcost'⟩ := ih _ (by omega) (z + indicator C) hz'n
  by_cases hvR : v ∈ R
  · have hdef : K.defects R (z + indicator C) = (K.defects R z).erase u := by
      rw [K.defects_add_of_bd_eq_mark R z (indicator C) hu'.1 hvR hbdC]
      ext w
      by_cases hwu : w = u
      · subst hwu; simp [mem_symmDiff, hu]
      · simp [mem_symmDiff, hwu]
    rw [hdef] at hcov' hcost'
    refine ⟨P', hP', hcov'.trans (erase_subset _ _), ?_⟩
    have huP : u ∉ cover P' := fun h => (mem_erase.mp (hcov' h)).1 rfl
    have hset : K.defects R z \ cover P' = insert u ((K.defects R z).erase u \ cover P') := by
      ext w
      by_cases hwu : w = u
      · subst hwu; simp [hu, huP]
      · simp [hwu]
    rw [hset, sum_insert (by simp)]
    have hr := (roughDist_le K.ends w hvR (u := u)).trans hdist
    linarith
  · have hvD : v ∈ K.defects R z := (K.mem_defects R).2 ⟨hvR, hv⟩
    rw [K.defects_add_of_bd_eq_mark_of_mem z _ (Ne.symm hvu) hu hvD hbdC] at hcov' hcost'
    have huP : u ∉ cover P' := fun h => by simpa using (mem_sdiff.mp (hcov' h)).2
    have hvP : v ∉ cover P' := fun h => by simpa using (mem_sdiff.mp (hcov' h)).2
    refine ⟨insert s(u, v) P', hP'.insert huP hvP
      (mem_filter.mpr ⟨mem_univ _, by simpa using Ne.symm hvu⟩), ?_, ?_⟩
    · rw [cover_insert]
      exact insert_subset hu (insert_subset hvD (hcov'.trans sdiff_subset))
    · have hnot : s(u, v) ∉ P' := fun h => huP (mem_cover.mpr ⟨_, h, Sym2.mem_mk_left _ _⟩)
      have hset : K.defects R z \ cover (insert s(u, v) P') =
          (K.defects R z \ {u, v}) \ cover P' := by
        rw [cover_insert]
        ext w
        simp only [mem_sdiff, mem_insert, mem_singleton]
        tauto
      rw [sum_insert hnot, hset]
      have : vertexDist K.ends w s(u, v) = chainDist K.ends w u v := rfl
      rw [this]
      linarith

/-- **Every error pairs up its defects** (§17.2.1, p. 336). The defects `D` of a `Z` error `z`
can be paired with each other or sent to the rough boundaries at a total distance at most the
cost of `z`. -/
theorem exists_pairing_cost_le (hw : ∀ e, 0 ≤ w e) {z : E → F2} {D : Finset V}
    (hz : K.defects R z = D) :
    ∃ P : Finset (Sym2 {v // v ∈ D}), IsMatching completeEdges P ∧
      pairingCost (defectDist K.ends w D) (defectRoughDist K.ends w R D) P ≤ chainCost w z := by
  obtain ⟨P, hP, hcov, hcost⟩ := K.exists_vertexPairing (R := R) hw z
  rw [hz] at hcov hcost
  obtain ⟨Q, hQ, himage, hcovQ⟩ := exists_subtype_matching hP hcov
  refine ⟨Q, hQ, ?_⟩
  have h1 : weight (defectDist K.ends w D) Q = ∑ e ∈ P, vertexDist K.ends w e := by
    rw [← himage, sum_image (Sym2.map.injective Subtype.val_injective).injOn, weight]
    refine sum_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | mk a b => rfl
  have h2 : ∑ a ∈ univ \ cover Q, defectRoughDist K.ends w R D a =
      ∑ u ∈ D \ cover P, roughDist K.ends w R u := by
    have : (univ \ cover Q).map (Function.Embedding.subtype _) = D \ cover P := by
      ext u
      simp only [mem_map, mem_sdiff, mem_univ, true_and, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a.property, fun h => ha ((hcovQ a).2 h)⟩
      · rintro ⟨hu, hPu⟩
        exact ⟨⟨u, hu⟩, fun h => hPu ((hcovQ _).1 h), rfl⟩
    rw [← this, sum_map]
    rfl
  rw [pairingCost, h1, h2]
  exact hcost

omit [Fintype V] in
/-- Summing the point masses of the elements of `D` gives the indicator of `D`. -/
theorem sum_single_subtype (D : Finset V) (v : V) :
    ∑ a : {x // x ∈ D}, (Pi.single a.val 1 : V → F2) v = if v ∈ D then 1 else 0 := by
  by_cases hv : v ∈ D
  · rw [ite_eq_left hv, sum_eq_single ⟨v, hv⟩ (fun b _ hb => Pi.single_eq_of_ne
      (fun h => hb (Subtype.ext h.symm)) _) (by simp), Pi.single_eq_same]
  · rw [ite_eq_right hv]
    exact sum_eq_zero fun a _ => Pi.single_eq_of_ne (by rintro rfl; exact hv a.property) _

/-- **A cheap pairing routes to a chain with the given defects.** If a pairing of the defects
`D` (off the rough boundaries) costs at most as much as all edges together, every pair and every
unpaired defect is joined by an actual chain, and the chain of the pairing has exactly the
defects `D`. -/
theorem defects_routePairing (hw : ∀ e, 0 ≤ w e) {D : Finset V} (hD : Disjoint D R)
    {P : Finset (Sym2 {v // v ∈ D})} (hP : IsMatching completeEdges P)
    (hcost : pairingCost (defectDist K.ends w D) (defectRoughDist K.ends w R D) P ≤
      ∑ e, w e) :
    K.defects R (routePairing K.ends w R D P) = D := by
  classical
  have hP0 := weight_nonneg (d := defectDist K.ends w D) hP
    (fun e _ => defectDist_nonneg K.ends hw D e)
  have hr : 0 ≤ ∑ a ∈ univ \ cover P, defectRoughDist K.ends w R D a :=
    sum_nonneg fun a _ => defectRoughDist_nonneg _ hw _ _ _
  rw [pairingCost] at hcost
  have hpair : ∀ e ∈ P, defectDist K.ends w D e ≤ ∑ e, w e := fun e he =>
    (single_le_sum (fun e _ => defectDist_nonneg K.ends hw D e) he).trans
      (by rw [← weight]; linarith)
  have hrough : ∀ a ∈ univ \ cover P, defectRoughDist K.ends w R D a ≤ ∑ e, w e :=
    fun a ha => (single_le_sum (fun a _ => defectRoughDist_nonneg K.ends hw R D a) ha).trans
      (by linarith)
  set g : {v // v ∈ D} → V → F2 := fun a => Pi.single a.val 1 with hg
  have hpairbd : ∀ e ∈ P, ∀ v ∉ R,
      bd K.ends (pairChain K.ends w D e) v = ∑ x ∈ e.toFinset, g x v := by
    intro e he v _
    have hdiag := (mem_filter.mp (hP.subset he)).2
    have hle := hpair e he
    induction e using Sym2.ind with
    | mk a b =>
      have hab : a ≠ b := by simpa using hdiag
      rw [defectDist_mk] at hle
      rw [pairChain_mk, bd_minChain K.ends w hle, Sym2.toFinset_mk_eq,
        sum_pair hab]
      rfl
  have hroughbd : ∀ a ∈ univ \ cover P, ∀ v ∉ R,
      bd K.ends (minChain K.ends w (EndpointPairing.mark a.val
        (nearestRough K.ends w R a.val))) v = g a v := by
    intro a ha v hv
    have hle : roughDist K.ends w R a.val ≤ ∑ e, w e := hrough a ha
    have hne := nonempty_of_roughDist_le K.ends w hle
    rw [← chainDist_nearestRough K.ends w hne] at hle
    have hvn : v ≠ nearestRough K.ends w R a.val := by
      rintro rfl
      exact hv (nearestRough_mem K.ends w hne a.val)
    rw [bd_minChain K.ends w hle, EndpointPairing.mark, Pi.add_apply, Pi.single_eq_of_ne hvn,
      add_zero]
  have htotal : ∀ v ∉ R, bd K.ends (routePairing K.ends w R D P) v = ∑ a, g a v := by
    intro v hv
    have e1 : bd K.ends (∑ e ∈ P, pairChain K.ends w D e) v = ∑ x ∈ cover P, g x v := by
      rw [bd, mulVec_sum, Finset.sum_apply, cover, sum_biUnion hP.pairwiseDisjoint]
      exact sum_congr rfl fun e he => hpairbd e he v hv
    have e2 : bd K.ends (∑ a ∈ univ \ cover P,
        minChain K.ends w (EndpointPairing.mark a.val
          (nearestRough K.ends w R a.val))) v =
        ∑ x ∈ univ \ cover P, g x v := by
      rw [bd, mulVec_sum, Finset.sum_apply]
      exact sum_congr rfl fun a ha => hroughbd a ha v hv
    rw [routePairing, bd, mulVec_add, Pi.add_apply, ← bd, ← bd, e1, e2,
      ← compl_eq_univ_sdiff, sum_add_sum_compl]
  ext v
  rw [mem_defects]
  by_cases hvR : v ∈ R
  · simp only [hvR, not_true_eq_false, false_and, false_iff]
    exact fun hvD => disjoint_left.mp hD hvD hvR
  · rw [htotal v hvR, hg, sum_single_subtype]
    by_cases hvD : v ∈ D <;> simp [hvR, hvD]

/-- The pairing read off a maximum-weight matching costs at most as much as any chain with the
same defects. -/
theorem pairingCost_pull_le_chainCost (hw : ∀ e, 0 ≤ w e) {D : Finset V} {C : 𝕜}
    (hC : ∀ e, defectDist K.ends w D e < C) (hCb : ∀ a, defectRoughDist K.ends w R D a < C)
    {M : Finset (Sym2 ({v // v ∈ D} ⊕ {v // v ∈ D}))}
    (hM : IsMaxWeight boundaryGraph
      (fun e => C - boundaryCost (defectDist K.ends w D) (defectRoughDist K.ends w R D) e) M)
    {z' : E → F2} (hz' : K.defects R z' = D) :
    pairingCost (defectDist K.ends w D) (defectRoughDist K.ends w R D) (pullPairing M) ≤
      chainCost w z' := by
  obtain ⟨P, hP, hc⟩ := K.exists_pairing_cost_le hw hz'
  exact (boundary_maxWeight_minPairing_of_lt (defectDist_nonneg K.ends hw D)
    (defectRoughDist_nonneg K.ends hw R D) hC hCb hM P hP).trans hc

/-- **Decoding by maximum-weight matching with weighted edges** (§17.2.1 and §17.2.3). Let every
edge `e` of the graph have a cost `w e ≥ 0`, and let `D` be the defects of a chain `z`. Build the
graph with the defects and one virtual boundary node per defect, with weights `C` minus the
distance between two defects, `C` minus the distance from a defect to the nearest boundary on the
edge joining a defect to its virtual node, and `C` between two virtual nodes, where distances are
least costs of joining chains and `C` exceeds all of them. Routing the pairs of any maximum-weight
matching, and sending the other defects to their nearest boundaries, gives a chain with exactly
the defects `D` and least cost among all chains with these defects. The unweighted case is
`decode_via_boundary_maxWeight`. -/
theorem decode_weighted_via_boundary_maxWeight (hw : ∀ e, 0 ≤ w e) {z : E → F2} {D : Finset V}
    (hz : K.defects R z = D) {C : 𝕜} (hC : ∀ e, defectDist K.ends w D e < C)
    (hCb : ∀ a, defectRoughDist K.ends w R D a < C)
    {M : Finset (Sym2 ({v // v ∈ D} ⊕ {v // v ∈ D}))}
    (hM : IsMaxWeight boundaryGraph
      (fun e => C - boundaryCost (defectDist K.ends w D) (defectRoughDist K.ends w R D) e) M) :
    K.defects R (routePairing K.ends w R D (pullPairing M)) = D ∧
      ∀ z' : E → F2, K.defects R z' = D →
        chainCost w (routePairing K.ends w R D (pullPairing M)) ≤ chainCost w z' := by
  have hDR : Disjoint D R := by
    subst hz
    exact disjoint_left.mpr fun v hv => ((K.mem_defects R).1 hv).1
  exact ⟨K.defects_routePairing hw hDR (pullPairing_isMatching hM.1)
      ((K.pairingCost_pull_le_chainCost hw hC hCb hM hz).trans (chainCost_le hw z)),
    fun z' hz' => (chainCost_routePairing_le K.ends hw R D _).trans
      (K.pairingCost_pull_le_chainCost hw hC hCb hM hz')⟩

/-- The decoded chain costs exactly the least pairing cost. -/
theorem chainCost_routePairing_pull (hw : ∀ e, 0 ≤ w e) {z : E → F2} {D : Finset V}
    (hz : K.defects R z = D) {C : 𝕜} (hC : ∀ e, defectDist K.ends w D e < C)
    (hCb : ∀ a, defectRoughDist K.ends w R D a < C)
    {M : Finset (Sym2 ({v // v ∈ D} ⊕ {v // v ∈ D}))}
    (hM : IsMaxWeight boundaryGraph
      (fun e => C - boundaryCost (defectDist K.ends w D) (defectRoughDist K.ends w R D) e) M) :
    chainCost w (routePairing K.ends w R D (pullPairing M)) =
      pairingCost (defectDist K.ends w D) (defectRoughDist K.ends w R D) (pullPairing M) :=
  le_antisymm (chainCost_routePairing_le K.ends hw R D _)
    (K.pairingCost_pull_le_chainCost hw hC hCb hM
      (K.decode_weighted_via_boundary_maxWeight hw hz hC hCb hM).1)

/-- **Decoding a surface code with boundaries by maximum-weight matching** (§17.2.1,
pp. 336–337, Fig. 17.14). Let `D` be the primal defects of a `Z` error `z`. Build the graph
with the defects and one virtual boundary node per defect, with weights `C` minus the distance
between two defects, `C` minus the distance from a defect to the nearest rough boundary on the
edge joining a defect to its virtual node, and `C` between two virtual nodes, where `C`
exceeds every distance and distances count edges (unit costs). Routing the pairs of any
maximum-weight matching, and sending the other defects to their nearest rough boundaries, gives a
chain with exactly the defects `D` and least weight among all chains with these defects.

**Book erratum:** in the graph as printed each virtual node is joined only to its own defect.
Then a maximum-weight matching may send two nearby defects to a distant boundary instead of
pairing them (`Edmonds.book_boundary_graph_fails`). The virtual nodes must also be joined to
each other, at distance `0` (`Edmonds.boundaryGraph`). -/
theorem decode_via_boundary_maxWeight {z : E → F2} {D : Finset V} (hz : K.defects R z = D)
    {C : ℚ} (hC : ∀ e, defectDist K.ends 1 D e < C)
    (hCb : ∀ a, defectRoughDist K.ends 1 R D a < C)
    {M : Finset (Sym2 ({v // v ∈ D} ⊕ {v // v ∈ D}))}
    (hM : IsMaxWeight boundaryGraph
      (fun e => C - boundaryCost (defectDist K.ends 1 D) (defectRoughDist K.ends 1 R D) e) M) :
    K.defects R (routePairing K.ends (1 : E → ℚ) R D (pullPairing M)) = D ∧
      ∀ z' : E → F2, K.defects R z' = D →
        hammingNorm (routePairing K.ends (1 : E → ℚ) R D (pullPairing M)) ≤ hammingNorm z' := by
  obtain ⟨h1, h2⟩ := K.decode_weighted_via_boundary_maxWeight (w := (1 : E → ℚ))
    (fun _ => zero_le_one) hz hC hCb hM
  refine ⟨h1, fun z' hz' => ?_⟩
  have := h2 z' hz'
  rw [chainCost_one, chainCost_one] at this
  exact_mod_cast this

/-- **Decoding with the constant `C = |E| + 2`** (§17.2.1): with unit costs every distance is at
most `|E| + 1`, so `C = |E| + 2` can be used in `decode_via_boundary_maxWeight`. -/
theorem decode_via_boundary_maxWeight_card {z : E → F2} {D : Finset V} (hz : K.defects R z = D)
    {M : Finset (Sym2 ({v // v ∈ D} ⊕ {v // v ∈ D}))}
    (hM : IsMaxWeight boundaryGraph (fun e => ((Fintype.card E : ℚ) + 2) -
      boundaryCost (defectDist K.ends 1 D) (defectRoughDist K.ends 1 R D) e) M) :
    K.defects R (routePairing K.ends (1 : E → ℚ) R D (pullPairing M)) = D ∧
      ∀ z' : E → F2, K.defects R z' = D →
        hammingNorm (routePairing K.ends (1 : E → ℚ) R D (pullPairing M)) ≤ hammingNorm z' := by
  have hcard : ∑ e : E, (1 : E → ℚ) e = Fintype.card E := by simp
  refine K.decode_via_boundary_maxWeight hz (fun e => ?_) (fun a => ?_) hM
  · induction e using Sym2.ind with
    | mk a b =>
      have := chainDist_le_sum_add_one K.ends (w := (1 : E → ℚ)) (fun _ => zero_le_one) a.val b.val
      rw [defectDist_mk]
      linarith
  · have := roughDist_le_sum_add_one K.ends (w := (1 : E → ℚ)) (fun _ => zero_le_one) R a.val
    rw [defectRoughDist]
    linarith

/-- **The corrected error lies in the code space** (§17.2.1): if a chain `c` has the same
defects as the error `z`, then `z + c` commutes with every `X_v` check. -/
theorem add_mem_C_X_dual_of_defects_eq [Fintype F] (S : Finset F) {z c : E → F2}
    (h : K.defects R c = K.defects R z) : z + c ∈ (K.code R S).C_X.dual := by
  rw [mem_C_X_dual_iff]
  intro v hv
  have hv' : bd K.ends c v ≠ 0 ↔ bd K.ends z v ≠ 0 := by
    have := congrArg (v ∈ ·) h
    simpa [mem_defects, hv] using this
  rw [bd, mulVec_add, Pi.add_apply, ← bd, ← bd]
  rcases F2.eq_zero_or_eq_one (bd K.ends z v) with hz | hz <;>
    rcases F2.eq_zero_or_eq_one (bd K.ends c v) with hc | hc <;>
    simp_all [F2.add_self]

omit [Fintype V] in
/-- **Dual defects, `X` errors and smooth boundaries** (§17.2.1, p. 336): the same decoding by
maximum-weight matching on the dual cellulation, with the smooth boundaries `S` in the role of
the rough ones. -/
theorem decode_dual_via_boundary_maxWeight [Fintype F] (S : Finset F) {x : E → F2}
    {D : Finset F} (hx : K.dual.defects S x = D) {C : ℚ} (hC : ∀ e, defectDist K.sides 1 D e < C)
    (hCb : ∀ a, defectRoughDist K.sides 1 S D a < C)
    {M : Finset (Sym2 ({f // f ∈ D} ⊕ {f // f ∈ D}))}
    (hM : IsMaxWeight boundaryGraph
      (fun e => C - boundaryCost (defectDist K.sides 1 D) (defectRoughDist K.sides 1 S D) e) M) :
    K.dual.defects S (routePairing K.sides (1 : E → ℚ) S D (pullPairing M)) = D ∧
      ∀ x' : E → F2, K.dual.defects S x' = D →
        hammingNorm (routePairing K.sides (1 : E → ℚ) S D (pullPairing M)) ≤ hammingNorm x' :=
  K.dual.decode_via_boundary_maxWeight hx hC hCb hM

end Cellulation

end BoundedSurface
