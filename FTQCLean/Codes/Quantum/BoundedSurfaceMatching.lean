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

Distances are measured by chains: `BoundedSurface.chainDist ends u v` is the least number of
edges of a chain with boundary `{u, v}`, and `BoundedSurface.roughDist ends R u` the least
distance from `u` to a vertex of `R`. A pair with no joining chain, or a defect when there is no
rough boundary, gets the distance `|E| + 1`, which no chain attains.

## Main results

* `Edmonds.isPerfect_of_isMaxWeight`, `Edmonds.boundary_maxWeight_minPairing_of_lt`: if `C`
  exceeds every distance, a maximum-weight matching of the corrected boundary graph is perfect
  and induces a pairing of the defects of least cost.
* `BoundedSurface.minWeight`, `BoundedSurface.chainDist`, `BoundedSurface.roughDist`: the
  distances of §17.2.1; `BoundedSurface.routePairing`: the chain of a pairing, with
  `BoundedSurface.hammingNorm_routePairing_le`.
* `BoundedSurface.Cellulation.exists_pairing_cost_le`: every error pairs up its defects, with
  each other or with the rough boundaries, at a cost at most its weight.
* `BoundedSurface.Cellulation.defects_routePairing`: a pairing of cost at most `|E|` routes to a
  chain with exactly the given defects.
* `BoundedSurface.Cellulation.decode_via_boundary_maxWeight`: **decoding by maximum-weight
  matching** gives a chain with the measured defects and least weight among all such chains;
  `decode_via_boundary_maxWeight_card` with `C = |E| + 2`, `hammingNorm_routePairing_pull`,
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
theorem isPerfect_of_isMaxWeight {dist : Sym2 D → ℚ} {bdist : D → ℚ} {C : ℚ}
    (hb : ∀ u, 0 ≤ bdist u) (hdC : ∀ e, dist e < C) (hbC : ∀ u, bdist u < C)
    {M : Finset (Sym2 (D ⊕ D))}
    (hM : IsMaxWeight boundaryGraph (fun e => C - boundaryCost dist bdist e) M) :
    IsPerfect boundaryGraph M := by
  refine ⟨hM.1, ?_⟩
  by_contra hfull
  set w : Sym2 (D ⊕ D) → ℚ := fun e => C - boundaryCost dist bdist e with hw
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
theorem boundary_maxWeight_minPairing_of_lt {dist : Sym2 D → ℚ} {bdist : D → ℚ} {C : ℚ}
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

variable {V E : Type*} [DecidableEq V] [Fintype E] (ends : E → V × V)

/-- The boundary `{u, v}` does not depend on the order of `u` and `v`. -/
theorem mark_comm (u v : V) : EndpointPairing.mark u v = EndpointPairing.mark v u :=
  add_comm _ _

/-- If some chain has boundary `s`, some weight is attained by a chain with boundary `s`. -/
theorem exists_hammingNorm_eq {s : V → F2} (h : ∃ c : E → F2, bd ends c = s) :
    ∃ n, ∃ c : E → F2, bd ends c = s ∧ hammingNorm c = n :=
  let ⟨c, hc⟩ := h
  ⟨_, c, hc, rfl⟩

open Classical in
/-- The least Hamming weight of a chain with boundary `s`, or `|E| + 1` if there is none. -/
noncomputable def minWeight (s : V → F2) : ℕ :=
  if h : ∃ c : E → F2, bd ends c = s then Nat.find (exists_hammingNorm_eq ends h)
  else Fintype.card E + 1

open Classical in
/-- A chain of least Hamming weight with boundary `s`, or `0` if there is none. -/
noncomputable def minChain (s : V → F2) : E → F2 :=
  if h : ∃ c : E → F2, bd ends c = s then (Nat.find_spec (exists_hammingNorm_eq ends h)).choose
  else 0

/-- If some chain has boundary `s`, `minChain` has boundary `s` and weight `minWeight`. -/
theorem minChain_spec {s : V → F2} (h : ∃ c : E → F2, bd ends c = s) :
    bd ends (minChain ends s) = s ∧ hammingNorm (minChain ends s) = minWeight ends s := by
  classical
  simp only [minChain, minWeight, dite_eq_left h]
  exact (Nat.find_spec (exists_hammingNorm_eq ends h)).choose_spec

/-- `minWeight` is at most the weight of any chain with the given boundary. -/
theorem minWeight_le {s : V → F2} {c : E → F2} (hc : bd ends c = s) :
    minWeight ends s ≤ hammingNorm c := by
  classical
  rw [minWeight, dite_eq_left ⟨c, hc⟩]
  exact Nat.find_min' _ ⟨c, hc, rfl⟩

/-- `minWeight` is at most `|E| + 1`. -/
theorem minWeight_le_card_add_one (s : V → F2) : minWeight ends s ≤ Fintype.card E + 1 := by
  by_cases h : ∃ c : E → F2, bd ends c = s
  · obtain ⟨c, hc⟩ := h
    exact (minWeight_le ends hc).trans (hammingNorm_le_card_fintype.trans (Nat.le_succ _))
  · classical
    rw [minWeight, dite_eq_right h]

/-- If `minWeight ≤ |E|`, some chain has boundary `s`. -/
theorem exists_bd_eq_of_minWeight_le {s : V → F2} (h : minWeight ends s ≤ Fintype.card E) :
    ∃ c : E → F2, bd ends c = s := by
  classical
  by_contra hn
  rw [minWeight, dite_eq_right hn] at h
  omega

/-- If `minWeight ≤ |E|`, the chain `minChain` has boundary `s`. -/
theorem bd_minChain {s : V → F2} (h : minWeight ends s ≤ Fintype.card E) :
    bd ends (minChain ends s) = s :=
  (minChain_spec ends (exists_bd_eq_of_minWeight_le ends h)).1

/-- The chain `minChain` weighs at most `minWeight`. -/
theorem hammingNorm_minChain_le (s : V → F2) :
    hammingNorm (minChain ends s) ≤ minWeight ends s := by
  by_cases h : ∃ c : E → F2, bd ends c = s
  · exact (minChain_spec ends h).2.le
  · classical
    rw [minChain, dite_eq_right h, hammingNorm_zero]
    exact Nat.zero_le _

/-- The distance `d(u, v)` of §17.2.1: the least number of edges of a chain joining `u` and
`v`, or `|E| + 1` if none exists. -/
noncomputable def chainDist (u v : V) : ℕ := minWeight ends (EndpointPairing.mark u v)

/-- The distance `d(u, v)` is symmetric. -/
theorem chainDist_comm (u v : V) : chainDist ends u v = chainDist ends v u := by
  rw [chainDist, chainDist, mark_comm]

/-- Every distance is at most `|E| + 1`. -/
theorem chainDist_le_card_add_one (u v : V) : chainDist ends u v ≤ Fintype.card E + 1 :=
  minWeight_le_card_add_one ends _

open Classical in
/-- The distance from `u` to the rough boundaries `R`: the least `chainDist ends u r` over
`r ∈ R`, or `|E| + 1` if `R` is empty. -/
noncomputable def roughDist (R : Finset V) (u : V) : ℕ :=
  if h : R.Nonempty then R.inf' h (chainDist ends u) else Fintype.card E + 1

open Classical in
/-- A vertex of `R` closest to `u` (or `u` itself if `R` is empty). -/
noncomputable def nearestRough (R : Finset V) (u : V) : V :=
  if h : R.Nonempty then (R.exists_min_image (chainDist ends u) h).choose else u

/-- A nearest rough boundary lies in `R`. -/
theorem nearestRough_mem {R : Finset V} (h : R.Nonempty) (u : V) : nearestRough ends R u ∈ R := by
  classical
  rw [nearestRough, dite_eq_left h]
  exact (R.exists_min_image (chainDist ends u) h).choose_spec.1

/-- The distance to a nearest rough boundary is the distance to the rough boundaries. -/
theorem chainDist_nearestRough {R : Finset V} (h : R.Nonempty) (u : V) :
    chainDist ends u (nearestRough ends R u) = roughDist ends R u := by
  classical
  have hs := (R.exists_min_image (chainDist ends u) h).choose_spec
  rw [nearestRough, roughDist, dite_eq_left h, dite_eq_left h]
  exact le_antisymm (le_inf' _ _ hs.2) (inf'_le _ hs.1)

/-- The distance to the rough boundaries is at most the distance to any of them. -/
theorem roughDist_le {R : Finset V} {u r : V} (hr : r ∈ R) :
    roughDist ends R u ≤ chainDist ends u r := by
  classical
  rw [roughDist, dite_eq_left ⟨r, hr⟩]
  exact inf'_le _ hr

/-- The distance to the rough boundaries is at most `|E| + 1`. -/
theorem roughDist_le_card_add_one (R : Finset V) (u : V) :
    roughDist ends R u ≤ Fintype.card E + 1 := by
  by_cases h : R.Nonempty
  · exact (roughDist_le ends (nearestRough_mem ends h u)).trans
      (chainDist_le_card_add_one ends _ _)
  · classical
    rw [roughDist, dite_eq_right h]

/-- A distance to the rough boundaries of at most `|E|` forces a rough boundary to exist. -/
theorem nonempty_of_roughDist_le {R : Finset V} {u : V}
    (h : roughDist ends R u ≤ Fintype.card E) : R.Nonempty := by
  classical
  by_contra hn
  rw [roughDist, dite_eq_right hn] at h
  omega

/-- The shortest chain to a nearest rough boundary weighs at most the distance to the rough
boundaries. -/
theorem hammingNorm_minChain_nearestRough_le (R : Finset V) (u : V) :
    hammingNorm (minChain ends (EndpointPairing.mark u (nearestRough ends R u))) ≤
      roughDist ends R u := by
  by_cases h : R.Nonempty
  · rw [← chainDist_nearestRough ends h]
    exact hammingNorm_minChain_le ends _
  · classical
    rw [nearestRough, dite_eq_right h, EndpointPairing.mark, F2.vec_add_self]
    refine (hammingNorm_minChain_le ends 0).trans ?_
    refine (minWeight_le ends (c := 0) ?_).trans ?_
    · simp
    · simp

end Distance

section Route

variable {V E : Type*} [DecidableEq V] [Fintype E] (ends : E → V × V)

/-- The distance between two defects of the defect set `D`, on unordered pairs. -/
noncomputable def defectDist (D : Finset V) : Sym2 {v // v ∈ D} → ℚ :=
  Sym2.lift ⟨fun a b => (chainDist ends a.val b.val : ℚ), fun a b => by
    dsimp only; rw [chainDist_comm]⟩

/-- The distance of the pair `s(a, b)` is `d(a, b)`. -/
@[simp] theorem defectDist_mk (D : Finset V) (a b : {v // v ∈ D}) :
    defectDist ends D s(a, b) = chainDist ends a.val b.val := rfl

/-- The distance from a defect of `D` to the rough boundaries `R`. -/
noncomputable def defectRoughDist (R D : Finset V) (a : {v // v ∈ D}) : ℚ :=
  roughDist ends R a.val

/-- Distances between defects are nonnegative. -/
theorem defectDist_nonneg (D : Finset V) (e : Sym2 {v // v ∈ D}) : 0 ≤ defectDist ends D e := by
  induction e using Sym2.ind with
  | mk a b => exact Nat.cast_nonneg _

/-- Distances from defects to the rough boundaries are nonnegative. -/
theorem defectRoughDist_nonneg (R D : Finset V) (a : {v // v ∈ D}) :
    0 ≤ defectRoughDist ends R D a :=
  Nat.cast_nonneg _

/-- A shortest chain joining the two defects of a pair. -/
noncomputable def pairChain (D : Finset V) : Sym2 {v // v ∈ D} → E → F2 :=
  Sym2.lift ⟨fun a b => minChain ends (EndpointPairing.mark a.val b.val), fun a b => by
    dsimp only; rw [mark_comm]⟩

/-- The chain of the pair `s(a, b)` is a shortest chain with boundary `{a, b}`. -/
@[simp] theorem pairChain_mk (D : Finset V) (a b : {v // v ∈ D}) :
    pairChain ends D s(a, b) = minChain ends (EndpointPairing.mark a.val b.val) := rfl

/-- The chain of a pair weighs at most the distance of the pair. -/
theorem hammingNorm_pairChain_le (D : Finset V) (e : Sym2 {v // v ∈ D}) :
    (hammingNorm (pairChain ends D e) : ℚ) ≤ defectDist ends D e := by
  induction e using Sym2.ind with
  | mk a b =>
    rw [pairChain_mk, defectDist_mk]
    exact_mod_cast hammingNorm_minChain_le ends _

/-- **The chain of a pairing.** The sum of a shortest chain joining the two defects of each
pair of `P`, and of a shortest chain from each defect not covered by `P` to a nearest rough
boundary. -/
noncomputable def routePairing (R D : Finset V) (P : Finset (Sym2 {v // v ∈ D})) : E → F2 :=
  ∑ e ∈ P, pairChain ends D e +
    ∑ a ∈ univ \ cover P, minChain ends (EndpointPairing.mark a.val (nearestRough ends R a.val))

/-- The weight of a sum of chains is at most the sum of their weights. -/
theorem hammingNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → E → F2) :
    hammingNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hammingNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (hammingNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- The chain of a pairing weighs at most the pairing cost. -/
theorem hammingNorm_routePairing_le (R D : Finset V) (P : Finset (Sym2 {v // v ∈ D})) :
    (hammingNorm (routePairing ends R D P) : ℚ) ≤
      pairingCost (defectDist ends D) (defectRoughDist ends R D) P := by
  have h := (hammingNorm_add_le _ _).trans (Nat.add_le_add (hammingNorm_sum_le P
    (pairChain ends D)) (hammingNorm_sum_le (univ \ cover P)
      fun a => minChain ends (EndpointPairing.mark a.val (nearestRough ends R a.val))))
  rw [routePairing]
  refine (Nat.cast_le.mpr h).trans ?_
  push_cast
  rw [pairingCost, weight]
  gcongr with e _ a _
  · exact hammingNorm_pairChain_le ends D e
  · rw [defectRoughDist]
    exact_mod_cast hammingNorm_minChain_nearestRough_le ends R a.val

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
noncomputable def vertexDist {V E : Type*} [DecidableEq V] [Fintype E] (ends : E → V × V) :
    Sym2 V → ℕ :=
  Sym2.lift ⟨chainDist ends, chainDist_comm ends⟩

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

namespace Cellulation

variable {V E F : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq F]
  (K : Cellulation V E F) {R : Finset V}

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
boundaries add up to at most the weight of `z`. -/
theorem exists_vertexPairing (z : E → F2) :
    ∃ P : Finset (Sym2 V), IsMatching completeEdges P ∧ cover P ⊆ K.defects R z ∧
      ∑ e ∈ P, vertexDist K.ends e + ∑ u ∈ K.defects R z \ cover P, roughDist K.ends R u ≤
        hammingNorm z := by
  suffices h : ∀ n, ∀ z : E → F2, hammingNorm z = n → ∃ P : Finset (Sym2 V),
      IsMatching completeEdges P ∧ cover P ⊆ K.defects R z ∧
      ∑ e ∈ P, vertexDist K.ends e + ∑ u ∈ K.defects R z \ cover P, roughDist K.ends R u ≤
        hammingNorm z from h _ z rfl
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z hzn
  by_cases hD : K.defects R z = ∅
  · exact ⟨∅, IsMatching.empty _, by simp [cover], by simp [hD]⟩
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
  have hdist : chainDist K.ends u v ≤ C.card :=
    (minWeight_le K.ends hbdC).trans_eq (hammingNorm_indicator C)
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
    have hr := (roughDist_le K.ends hvR (u := u)).trans hdist
    omega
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
      have : vertexDist K.ends s(u, v) = chainDist K.ends u v := rfl
      omega

/-- **Every error pairs up its defects** (§17.2.1, p. 336). The defects `D` of a `Z` error `z`
can be paired with each other or sent to the rough boundaries at a total distance at most the
weight of `z`. -/
theorem exists_pairing_cost_le {z : E → F2} {D : Finset V}
    (hz : K.defects R z = D) :
    ∃ P : Finset (Sym2 {v // v ∈ D}), IsMatching completeEdges P ∧
      pairingCost (defectDist K.ends D) (defectRoughDist K.ends R D) P ≤ hammingNorm z := by
  obtain ⟨P, hP, hcov, hcost⟩ := K.exists_vertexPairing (R := R) z
  rw [hz] at hcov hcost
  obtain ⟨Q, hQ, himage, hcovQ⟩ := exists_subtype_matching hP hcov
  refine ⟨Q, hQ, ?_⟩
  have h1 : weight (defectDist K.ends D) Q = ∑ e ∈ P, (vertexDist K.ends e : ℚ) := by
    rw [← himage, sum_image (Sym2.map.injective Subtype.val_injective).injOn, weight]
    refine sum_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | mk a b => rfl
  have h2 : ∑ a ∈ univ \ cover Q, defectRoughDist K.ends R D a =
      ∑ u ∈ D \ cover P, (roughDist K.ends R u : ℚ) := by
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
  exact_mod_cast hcost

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
`D` (off the rough boundaries) costs at most the number of edges, every pair and every unpaired
defect is joined by an actual chain, and the chain of the pairing has exactly the defects
`D`. -/
theorem defects_routePairing {D : Finset V} (hD : Disjoint D R)
    {P : Finset (Sym2 {v // v ∈ D})} (hP : IsMatching completeEdges P)
    (hcost : pairingCost (defectDist K.ends D) (defectRoughDist K.ends R D) P ≤
      Fintype.card E) :
    K.defects R (routePairing K.ends R D P) = D := by
  classical
  have hw := weight_nonneg (d := defectDist K.ends D) hP
    (fun e _ => defectDist_nonneg K.ends D e)
  have hr : 0 ≤ ∑ a ∈ univ \ cover P, defectRoughDist K.ends R D a :=
    sum_nonneg fun a _ => defectRoughDist_nonneg _ _ _ _
  rw [pairingCost] at hcost
  have hpair : ∀ e ∈ P, defectDist K.ends D e ≤ Fintype.card E := fun e he =>
    (single_le_sum (fun e _ => defectDist_nonneg K.ends D e) he).trans
      (by rw [← weight]; linarith)
  have hrough : ∀ a ∈ univ \ cover P, defectRoughDist K.ends R D a ≤ Fintype.card E :=
    fun a ha => (single_le_sum (fun a _ => defectRoughDist_nonneg K.ends R D a) ha).trans
      (by linarith)
  set g : {v // v ∈ D} → V → F2 := fun a => Pi.single a.val 1 with hg
  have hpairbd : ∀ e ∈ P, ∀ v ∉ R,
      bd K.ends (pairChain K.ends D e) v = ∑ x ∈ e.toFinset, g x v := by
    intro e he v _
    have hdiag := (mem_filter.mp (hP.subset he)).2
    have hle := hpair e he
    induction e using Sym2.ind with
    | mk a b =>
      have hab : a ≠ b := by simpa using hdiag
      rw [defectDist_mk] at hle
      rw [pairChain_mk, bd_minChain K.ends (by exact_mod_cast hle), Sym2.toFinset_mk_eq,
        sum_pair hab]
      rfl
  have hroughbd : ∀ a ∈ univ \ cover P, ∀ v ∉ R,
      bd K.ends (minChain K.ends (EndpointPairing.mark a.val (nearestRough K.ends R a.val))) v =
        g a v := by
    intro a ha v hv
    have hle : roughDist K.ends R a.val ≤ Fintype.card E := by
      have := hrough a ha
      rw [defectRoughDist] at this
      exact_mod_cast this
    have hne := nonempty_of_roughDist_le K.ends hle
    rw [← chainDist_nearestRough K.ends hne] at hle
    have hvn : v ≠ nearestRough K.ends R a.val := by
      rintro rfl
      exact hv (nearestRough_mem K.ends hne a.val)
    rw [bd_minChain K.ends hle, EndpointPairing.mark, Pi.add_apply, Pi.single_eq_of_ne hvn,
      add_zero]
  have htotal : ∀ v ∉ R, bd K.ends (routePairing K.ends R D P) v = ∑ a, g a v := by
    intro v hv
    have e1 : bd K.ends (∑ e ∈ P, pairChain K.ends D e) v = ∑ x ∈ cover P, g x v := by
      rw [bd, mulVec_sum, Finset.sum_apply, cover, sum_biUnion hP.pairwiseDisjoint]
      exact sum_congr rfl fun e he => hpairbd e he v hv
    have e2 : bd K.ends (∑ a ∈ univ \ cover P,
        minChain K.ends (EndpointPairing.mark a.val (nearestRough K.ends R a.val))) v =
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

/-- The pairing read off a maximum-weight matching costs at most the weight of any chain with
the same defects. -/
theorem pairingCost_pull_le_hammingNorm {D : Finset V} {C : ℚ}
    (hC : ∀ e, defectDist K.ends D e < C) (hCb : ∀ a, defectRoughDist K.ends R D a < C)
    {M : Finset (Sym2 ({v // v ∈ D} ⊕ {v // v ∈ D}))}
    (hM : IsMaxWeight boundaryGraph
      (fun e => C - boundaryCost (defectDist K.ends D) (defectRoughDist K.ends R D) e) M)
    {z' : E → F2} (hz' : K.defects R z' = D) :
    pairingCost (defectDist K.ends D) (defectRoughDist K.ends R D) (pullPairing M) ≤
      hammingNorm z' := by
  obtain ⟨P, hP, hc⟩ := K.exists_pairing_cost_le hz'
  exact (boundary_maxWeight_minPairing_of_lt (defectDist_nonneg K.ends D)
    (defectRoughDist_nonneg K.ends R D) hC hCb hM P hP).trans hc

/-- **Decoding a surface code with boundaries by maximum-weight matching** (§17.2.1,
pp. 336–337, Fig. 17.14). Let `D` be the primal defects of a `Z` error `z`. Build the graph
with the defects and one virtual boundary node per defect, with weights `C` minus the distance
between two defects, `C` minus the distance from a defect to the nearest rough boundary on the
edge joining a defect to its virtual node, and `C` between two virtual nodes, where `C`
exceeds every distance. Routing the pairs of any maximum-weight matching, and sending the
other defects to their nearest rough boundaries, gives a chain with exactly the defects `D`
and least weight among all chains with these defects.

**Book erratum:** in the graph as printed each virtual node is joined only to its own defect.
Then a maximum-weight matching may send two nearby defects to a distant boundary instead of
pairing them (`Edmonds.book_boundary_graph_fails`). The virtual nodes must also be joined to
each other, at distance `0` (`Edmonds.boundaryGraph`). -/
theorem decode_via_boundary_maxWeight {z : E → F2} {D : Finset V} (hz : K.defects R z = D)
    {C : ℚ} (hC : ∀ e, defectDist K.ends D e < C)
    (hCb : ∀ a, defectRoughDist K.ends R D a < C)
    {M : Finset (Sym2 ({v // v ∈ D} ⊕ {v // v ∈ D}))}
    (hM : IsMaxWeight boundaryGraph
      (fun e => C - boundaryCost (defectDist K.ends D) (defectRoughDist K.ends R D) e) M) :
    K.defects R (routePairing K.ends R D (pullPairing M)) = D ∧
      ∀ z' : E → F2, K.defects R z' = D →
        hammingNorm (routePairing K.ends R D (pullPairing M)) ≤ hammingNorm z' := by
  have hDR : Disjoint D R := by
    subst hz
    exact disjoint_left.mpr fun v hv => ((K.mem_defects R).1 hv).1
  refine ⟨K.defects_routePairing hDR (pullPairing_isMatching hM.1) ?_, fun z' hz' => ?_⟩
  · exact (K.pairingCost_pull_le_hammingNorm hC hCb hM hz).trans
      (by exact_mod_cast hammingNorm_le_card_fintype)
  · exact_mod_cast (hammingNorm_routePairing_le K.ends R D _).trans
      (K.pairingCost_pull_le_hammingNorm hC hCb hM hz')

/-- The decoded chain weighs exactly the least pairing cost. -/
theorem hammingNorm_routePairing_pull {z : E → F2} {D : Finset V} (hz : K.defects R z = D)
    {C : ℚ} (hC : ∀ e, defectDist K.ends D e < C)
    (hCb : ∀ a, defectRoughDist K.ends R D a < C)
    {M : Finset (Sym2 ({v // v ∈ D} ⊕ {v // v ∈ D}))}
    (hM : IsMaxWeight boundaryGraph
      (fun e => C - boundaryCost (defectDist K.ends D) (defectRoughDist K.ends R D) e) M) :
    (hammingNorm (routePairing K.ends R D (pullPairing M)) : ℚ) =
      pairingCost (defectDist K.ends D) (defectRoughDist K.ends R D) (pullPairing M) :=
  le_antisymm (hammingNorm_routePairing_le K.ends R D _)
    (K.pairingCost_pull_le_hammingNorm hC hCb hM (K.decode_via_boundary_maxWeight hz hC hCb hM).1)

/-- **Decoding with the constant `C = |E| + 2`** (§17.2.1): every distance is at most
`|E| + 1`, so `C = |E| + 2` can be used in `decode_via_boundary_maxWeight`. -/
theorem decode_via_boundary_maxWeight_card {z : E → F2} {D : Finset V} (hz : K.defects R z = D)
    {M : Finset (Sym2 ({v // v ∈ D} ⊕ {v // v ∈ D}))}
    (hM : IsMaxWeight boundaryGraph (fun e => ((Fintype.card E : ℚ) + 2) -
      boundaryCost (defectDist K.ends D) (defectRoughDist K.ends R D) e) M) :
    K.defects R (routePairing K.ends R D (pullPairing M)) = D ∧
      ∀ z' : E → F2, K.defects R z' = D →
        hammingNorm (routePairing K.ends R D (pullPairing M)) ≤ hammingNorm z' := by
  refine K.decode_via_boundary_maxWeight hz (fun e => ?_) (fun a => ?_) hM
  · induction e using Sym2.ind with
    | mk a b =>
      have := chainDist_le_card_add_one K.ends a.val b.val
      rw [defectDist_mk]
      have : (chainDist K.ends a.val b.val : ℚ) ≤ Fintype.card E + 1 := by exact_mod_cast this
      linarith
  · have := roughDist_le_card_add_one K.ends R a.val
    have : (roughDist K.ends R a.val : ℚ) ≤ Fintype.card E + 1 := by exact_mod_cast this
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
    {D : Finset F} (hx : K.dual.defects S x = D) {C : ℚ} (hC : ∀ e, defectDist K.sides D e < C)
    (hCb : ∀ a, defectRoughDist K.sides S D a < C)
    {M : Finset (Sym2 ({f // f ∈ D} ⊕ {f // f ∈ D}))}
    (hM : IsMaxWeight boundaryGraph
      (fun e => C - boundaryCost (defectDist K.sides D) (defectRoughDist K.sides S D) e) M) :
    K.dual.defects S (routePairing K.sides S D (pullPairing M)) = D ∧
      ∀ x' : E → F2, K.dual.defects S x' = D →
        hammingNorm (routePairing K.sides S D (pullPairing M)) ≤ hammingNorm x' :=
  K.dual.decode_via_boundary_maxWeight hx hC hCb hM

end Cellulation

end BoundedSurface
