/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin

/-!
# Weighted matchings and the invariants of Edmonds' algorithm

This file formalizes the graph-theoretic content of Gottesman, *Surviving as a Quantum
Computer in a Classical World* (2026 draft), §17.2.1–§17.2.2.

A graph is a finite set `E` of edges `Sym2 V` with no self-edges (Definition 17.3), a
matching is a subset of `E` whose edges pairwise share no vertex, and its weight is the sum
of the edge weights.

## Main results

* `weight_le_objective`, `isMaxWeight_of_slack`: the optimality certificate of Edmonds'
  algorithm. Vertex weights `xᵢ ≥ 0` (Eq. (17.7)) together with nonnegative weights on odd
  vertex sets dominate every matching. A matching whose edges are tight (Eq. (17.6)), whose
  unmatched vertices have weight zero, and which is full inside every odd set of positive
  weight is a maximum-weight matching. The book states this final claim and omits the proof.
* `isMaxWeight_of_vertex_certificate`: the case without odd sets, which is exactly the
  termination condition stated in the book after Algorithm 17.6.
* `triangle_no_vertex_certificate`, `triangle_blossom_certificate`: vertex weights alone are
  not enough. A triangle with unit weights has no vertex-only certificate, but one weight on
  the whole odd cycle certifies optimality. This is why collapsed blossoms carry weights.
* `AugPath`, `reverse_isMatching`, `weight_reverse`, `card_reverse`: Definition 17.5 and
  Subroutine 17.1. Reversing an augmenting path gives a matching. If every edge of the path
  is tight, the weight grows by exactly `x₁ + xₙ`; when `vₙ` is unmatched the number of
  edges grows by one.
* `berge`, `isMaxCard_iff_no_augPath`: Berge's theorem. A matching has maximum cardinality
  if and only if it has no augmenting path between two unmatched vertices. The proof removes
  common edges and balanced alternating paths and follows a longest alternating path.
* `PlantedTree`, `PlantedTree.grow`: Definition 17.4 and case 2 of Subroutine 17.5. Growing
  the tree by a tight edge and a matched edge keeps it a planted tree.
* `collapse_feasible`, `collapse_tight_of_tight`, `collapse_exists_tight`: Eqs. (17.8)–(17.9)
  for the edge replacing a family of edges into a blossom, when the replacement weight is
  the *largest* of the candidate values. `book_collapse_rule_breaks_tightness` shows that
  the rule printed in the book ("use the one which gives the lowest value") can turn a tight
  edge into a non-tight one, contradicting Eq. (17.9).
* `adjust_nonneg`, `PlantedTree.pot_adjust_matched`, `adjust_feasible`: Subroutine 17.4.
  Matched and tree edges keep their potential. The step `Δ` must be
  at most half the slack of an edge with both ends outer. `book_adjust_rule_violates` shows
  that the bound `Δ ≤ Δ₂` of Eq. (17.10) alone breaks Eq. (17.7) on a planted tree.
* `isMaxWeight_iff_minCost`: the reduction of §17.2.1. With weights `C - d` and `C`
  large enough, maximum-weight matchings are exactly the perfect matchings of minimum total
  cost `d`. `isMaxWeight_complete_iff_minCost` is the version on a complete graph, where
  `C` only has to exceed every distance.
* `book_boundary_graph_fails`, `boundary_maxWeight_minPairing`: on the graph with one
  virtual boundary node per defect described in §17.2.1, a maximum-weight matching can send
  two nearby defects to a distant boundary. Joining the virtual nodes to each other at
  distance zero (`boundaryGraph`) restores the reduction: every maximum-weight matching
  induces a pairing of minimum cost, counting distances to the boundary for unpaired defects.

The decoder content of §17.2.1 for the toric code itself is in
`FTQCLean.Codes.Quantum.ToricMatching` and `FTQCLean.Binary.MatchingDual`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.1 and §17.2.2 (Definitions 17.3–17.6, Subroutines 17.1–17.5, Algorithm 17.6).
-/

namespace Edmonds

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Definition 17.3: graphs, matchings and weights -/

/-- A finite edge set has no self-edges. -/
def Loopless (E : Finset (Sym2 V)) : Prop := ∀ e ∈ E, ¬ e.IsDiag

/-- A matching in the graph with edge set `E`: no two of its edges share a vertex. -/
structure IsMatching (E M : Finset (Sym2 V)) : Prop where
  subset : M ⊆ E
  disjoint : ∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ e → v ∈ f → e = f

/-- The weight `wt M = ∑_{e ∈ M} w e` of a set of edges. The algorithm of §17.2.2 computes with
rational weights; the reductions to matchings of §17.2.1 and §17.2.3 hold over every ordered field
`𝕜`, for instance for the real log-odds weights of §17.2.3. -/
def weight {𝕜 : Type*} [AddCommMonoid 𝕜] (w : Sym2 V → 𝕜) (M : Finset (Sym2 V)) : 𝕜 :=
  ∑ e ∈ M, w e

/-- The vertices matched by `M`. -/
def cover (M : Finset (Sym2 V)) : Finset V := M.biUnion Sym2.toFinset

theorem mem_cover {M : Finset (Sym2 V)} {v : V} : v ∈ cover M ↔ ∃ e ∈ M, v ∈ e := by
  simp [cover, Sym2.mem_toFinset]

/-- A maximum-weight matching. -/
def IsMaxWeight {𝕜 : Type*} [AddCommMonoid 𝕜] [LE 𝕜] (E : Finset (Sym2 V)) (w : Sym2 V → 𝕜)
    (M : Finset (Sym2 V)) : Prop :=
  IsMatching E M ∧ ∀ M', IsMatching E M' → weight w M' ≤ weight w M

omit [DecidableEq V] in
theorem IsMatching.mono {E M N : Finset (Sym2 V)} (h : IsMatching E M) (hN : N ⊆ M) :
    IsMatching E N :=
  ⟨hN.trans h.subset, fun e he f hf v hv hv' => h.disjoint e (hN he) f (hN hf) v hv hv'⟩

omit [DecidableEq V] in
theorem IsMatching.empty (E : Finset (Sym2 V)) : IsMatching E ∅ :=
  ⟨empty_subset _, by simp⟩

theorem IsMatching.pairwiseDisjoint {E M : Finset (Sym2 V)} (h : IsMatching E M) :
    (M : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
  intro e he f hf hne
  rw [Function.onFun, Finset.disjoint_left]
  intro v hv hv'
  exact hne (h.disjoint e he f hf v (Sym2.mem_toFinset.mp hv) (Sym2.mem_toFinset.mp hv'))

/-- The sum of a vertex function over the two ends of an edge. -/
def pot (x : V → ℚ) (e : Sym2 V) : ℚ := ∑ v ∈ e.toFinset, x v

theorem pot_mk (x : V → ℚ) {a b : V} (hab : a ≠ b) : pot x s(a, b) = x a + x b := by
  rw [pot, Sym2.toFinset_mk_eq, Finset.sum_pair hab]

/-- Summing the end weights over a matching counts each matched vertex once. -/
theorem sum_pot {E M : Finset (Sym2 V)} (h : IsMatching E M) (x : V → ℚ) :
    ∑ e ∈ M, pot x e = ∑ v ∈ cover M, x v := by
  rw [cover, Finset.sum_biUnion h.pairwiseDisjoint]
  rfl

/-- A loopless matching covers exactly two vertices per edge. -/
theorem card_cover {E M : Finset (Sym2 V)} (hE : Loopless E) (h : IsMatching E M) :
    (cover M).card = 2 * M.card := by
  rw [cover, Finset.card_biUnion h.pairwiseDisjoint, Finset.sum_congr rfl
    (fun e he => Sym2.card_toFinset_of_not_isDiag e (hE e (h.subset he))), Finset.sum_const,
    smul_eq_mul, mul_comm]

/-- The edges of `M` with both ends in `B`. -/
def inside (M : Finset (Sym2 V)) (B : Finset V) : Finset (Sym2 V) :=
  M.filter fun e => e.toFinset ⊆ B

/-- A matching has at most `⌊|B| / 2⌋` edges inside a vertex set `B`. -/
theorem two_mul_card_inside_le {E M : Finset (Sym2 V)} (hE : Loopless E) (h : IsMatching E M)
    (B : Finset V) : 2 * (inside M B).card ≤ B.card := by
  have hm : IsMatching E (inside M B) := h.mono (filter_subset _ _)
  rw [← card_cover hE hm]
  apply card_le_card
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_cover.mp hv
  exact (mem_filter.mp he).2 (Sym2.mem_toFinset.mpr hve)

theorem card_inside_le {E M : Finset (Sym2 V)} (hE : Loopless E) (h : IsMatching E M)
    (B : Finset V) : (inside M B).card ≤ B.card / 2 := by
  have := two_mul_card_inside_le hE h B
  omega

/-! ### The optimality certificate (end of §17.2.2) -/

/-- Dual variables of Edmonds' algorithm: a weight `xᵥ` per vertex and a weight `z_B` per
listed vertex set `B`. In the algorithm each listed set is the vertex set of a collapsed
blossom. -/
structure Dual (V : Type*) where
  /-- Vertex weights. -/
  x : V → ℚ
  /-- The listed vertex sets. -/
  sets : Finset (Finset V)
  /-- Weights of the listed sets. -/
  z : Finset V → ℚ

namespace Dual

/-- The amount the dual variables pay on an edge: its two vertex weights plus the weights
of the listed sets containing both ends. -/
def load (d : Dual V) (e : Sym2 V) : ℚ :=
  pot d.x e + ∑ B ∈ d.sets with e.toFinset ⊆ B, d.z B

/-- Eq. (17.7), together with nonnegativity of all dual variables. -/
structure Feasible (E : Finset (Sym2 V)) (w : Sym2 V → ℚ) (d : Dual V) : Prop where
  x_nonneg : ∀ v, 0 ≤ d.x v
  z_nonneg : ∀ B ∈ d.sets, 0 ≤ d.z B
  cover : ∀ e ∈ E, w e ≤ d.load e

/-- The dual objective `∑ xᵥ + ∑ z_B ⌊|B| / 2⌋`. -/
def objective [Fintype V] (d : Dual V) : ℚ :=
  ∑ v, d.x v + ∑ B ∈ d.sets, d.z B * ((B.card / 2 : ℕ) : ℚ)

/-- Complementary slackness between a matching and dual variables. Matched edges are tight
(Eq. (17.6)), unmatched vertices have weight zero, and a set with positive weight contains
as many matched edges as it can. -/
structure Slack (w : Sym2 V → ℚ) (d : Dual V) (M : Finset (Sym2 V)) : Prop where
  tight : ∀ e ∈ M, w e = d.load e
  unmatched : ∀ v, v ∉ cover M → d.x v = 0
  full : ∀ B ∈ d.sets, 0 < d.z B → (inside M B).card = B.card / 2

end Dual

/-- Total set payments over the edges of `M`, regrouped by set. -/
theorem sum_load {E M : Finset (Sym2 V)} (h : IsMatching E M) (d : Dual V) :
    ∑ e ∈ M, d.load e =
      ∑ v ∈ cover M, d.x v + ∑ B ∈ d.sets, d.z B * ((inside M B).card : ℚ) := by
  simp only [Dual.load, Finset.sum_add_distrib, sum_pot h, Finset.sum_filter]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- **Weak duality.** Feasible dual variables bound the weight of every matching. -/
theorem weight_le_objective [Fintype V] {E M : Finset (Sym2 V)} {w : Sym2 V → ℚ} {d : Dual V}
    (hE : Loopless E) (h : IsMatching E M) (hd : d.Feasible E w) :
    weight w M ≤ d.objective := by
  calc weight w M ≤ ∑ e ∈ M, d.load e :=
        Finset.sum_le_sum fun e he => hd.cover e (h.subset he)
    _ = ∑ v ∈ cover M, d.x v + ∑ B ∈ d.sets, d.z B * ((inside M B).card : ℚ) := sum_load h d
    _ ≤ d.objective := by
      apply add_le_add
      · exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun v _ _ => hd.x_nonneg v
      · refine Finset.sum_le_sum fun B hB => ?_
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_inside_le hE h B)
          (hd.z_nonneg B hB)

/-- Under complementary slackness the weight of the matching equals the dual objective. -/
theorem weight_eq_objective [Fintype V] {E M : Finset (Sym2 V)} {w : Sym2 V → ℚ} {d : Dual V}
    (h : IsMatching E M) (hd : d.Feasible E w) (hs : d.Slack w M) :
    weight w M = d.objective := by
  calc weight w M = ∑ e ∈ M, d.load e := Finset.sum_congr rfl hs.tight
    _ = ∑ v ∈ cover M, d.x v + ∑ B ∈ d.sets, d.z B * ((inside M B).card : ℚ) := sum_load h d
    _ = d.objective := by
      congr 1
      · exact Finset.sum_subset (subset_univ _) fun v _ hv => hs.unmatched v hv
      · refine Finset.sum_congr rfl fun B hB => ?_
        rcases (hd.z_nonneg B hB).lt_or_eq with hz | hz
        · rw [hs.full B hB hz]
        · simp [← hz]

/-- **Optimality certificate of Edmonds' algorithm.** A matching admitting feasible dual
variables in complementary slackness with it is a maximum-weight matching. -/
theorem isMaxWeight_of_slack [Finite V] {E M : Finset (Sym2 V)} {w : Sym2 V → ℚ}
    {d : Dual V} (hE : Loopless E) (h : IsMatching E M) (hd : d.Feasible E w)
    (hs : d.Slack w M) : IsMaxWeight E w M :=
  have := Fintype.ofFinite V
  ⟨h, fun _ h' => (weight_le_objective hE h' hd).trans (weight_eq_objective h hd hs).ge⟩

/-- **The termination condition of Algorithm 17.6.** Vertex weights `xᵢ ≥ 0` with
`xᵢ + xⱼ ≥ wᵢⱼ` on every edge (Eq. (17.7)), equality on matched edges (Eq. (17.6)) and
`xᵢ = 0` on unmatched vertices certify a maximum-weight matching. -/
theorem isMaxWeight_of_vertex_certificate [Finite V] {E M : Finset (Sym2 V)}
    {w : Sym2 V → ℚ} (x : V → ℚ) (hE : Loopless E) (h : IsMatching E M)
    (hx : ∀ v, 0 ≤ x v) (hfeas : ∀ e ∈ E, w e ≤ pot x e) (htight : ∀ e ∈ M, w e = pot x e)
    (hzero : ∀ v, v ∉ cover M → x v = 0) : IsMaxWeight E w M := by
  let d : Dual V := ⟨x, ∅, fun _ => 0⟩
  have hload : ∀ e, d.load e = pot x e := fun e => by simp [d, Dual.load]
  exact isMaxWeight_of_slack hE h
    ⟨hx, by simp [d], fun e he => (hload e).symm ▸ hfeas e he⟩
    ⟨fun e he => (hload e).symm ▸ htight e he, hzero, by simp [d]⟩

/-! ### Why blossoms carry weights -/

section Triangle

/-- The three edges of a triangle. -/
def triangle : Finset (Sym2 (Fin 3)) := {s(0, 1), s(0, 2), s(1, 2)}

theorem triangle_loopless : Loopless triangle := by
  simp [Loopless, triangle]

/-- A triangle with unit edge weights has **no** vertex-only optimality certificate: no
matching and vertex weights satisfy Eqs. (17.6)–(17.7) with zero weight on unmatched
vertices. -/
theorem triangle_no_vertex_certificate :
    ¬ ∃ (M : Finset (Sym2 (Fin 3))) (x : Fin 3 → ℚ), IsMatching triangle M ∧
      (∀ e ∈ triangle, (1 : ℚ) ≤ pot x e) ∧ (∀ e ∈ M, (1 : ℚ) = pot x e) ∧
      (∀ v, v ∉ cover M → x v = 0) := by
  rintro ⟨M, x, hM, hfeas, htight, hzero⟩
  have hsum : (M.card : ℚ) = ∑ v, x v := by
    calc (M.card : ℚ) = ∑ e ∈ M, pot x e := by
          rw [← Finset.sum_congr rfl htight]; simp
      _ = ∑ v ∈ cover M, x v := sum_pot hM x
      _ = ∑ v, x v := Finset.sum_subset (subset_univ _) fun v _ hv => hzero v hv
  have hcard : 2 * M.card ≤ 3 := by
    rw [← card_cover triangle_loopless hM]
    exact (card_le_univ _).trans (by simp)
  have h01 := hfeas s(0, 1) (by simp [triangle])
  have h02 := hfeas s(0, 2) (by simp [triangle])
  have h12 := hfeas s(1, 2) (by simp [triangle])
  rw [pot_mk x (by decide)] at h01 h02 h12
  rw [Fin.sum_univ_three] at hsum
  have : M.card ≤ 1 := by omega
  have : (M.card : ℚ) ≤ 1 := by exact_mod_cast this
  linarith

/-- The same triangle is certified once the whole odd cycle carries weight one. -/
theorem triangle_blossom_certificate :
    IsMaxWeight triangle (fun _ => (1 : ℚ)) {s(0, 1)} := by
  let d : Dual (Fin 3) := ⟨fun _ => 0, {univ}, fun _ => 1⟩
  have hload : ∀ e, d.load e = 1 := fun e => by
    simp [d, Dual.load, pot, Finset.filter_singleton]
  have hm : IsMatching triangle {s(0, 1)} :=
    ⟨by simp [triangle], by simp⟩
  refine isMaxWeight_of_slack triangle_loopless hm
    ⟨fun _ => le_rfl, by simp [d], fun e _ => (hload e).ge⟩
    ⟨fun e _ => (hload e).symm, fun _ _ => rfl, ?_⟩
  intro B hB _
  simp only [d, Finset.mem_singleton] at hB
  subst hB
  decide

end Triangle

/-! ### Definition 17.5 and Subroutine 17.1: reversing an augmenting path -/

section Augmenting

/-- **Definition 17.5.** An augmenting path `v₁, …, vₙ` (here `p 0, …, p (n - 1)`) for the
matching `M` and vertex weights `x`: its first vertex is unmatched, its last vertex is
unmatched or has weight zero, the edges `e₂₃, e₄₅, …` lie in `M`, and a matched last
vertex is matched to the previous vertex. -/
structure AugPath (E M : Finset (Sym2 V)) (x : V → ℚ) where
  /-- Number of vertices. -/
  n : ℕ
  /-- The vertices, `p 0 = v₁`. -/
  p : ℕ → V
  two_le : 2 ≤ n
  inj : ∀ i j, i < n → j < n → p i = p j → i = j
  adj : ∀ i, i + 1 < n → s(p i, p (i + 1)) ∈ E
  start : p 0 ∉ cover M
  last : p (n - 1) ∉ cover M ∨ x (p (n - 1)) = 0
  odd_mem : ∀ i, i + 1 < n → Odd i → s(p i, p (i + 1)) ∈ M
  last_mate : ∀ e ∈ M, p (n - 1) ∈ e → e = s(p (n - 2), p (n - 1))

namespace AugPath

variable {E M : Finset (Sym2 V)} {x : V → ℚ} (P : AugPath E M x)

/-- The `i`-th edge `e_{i+1,i+2}` of the path. -/
def edge (i : ℕ) : Sym2 V := s(P.p i, P.p (i + 1))

/-- The path edges in `M`. -/
def oddEdges : Finset (Sym2 V) := ((range (P.n - 1)).filter Odd).image P.edge

/-- The path edges outside `M`. -/
def evenEdges : Finset (Sym2 V) := ((range (P.n - 1)).filter Even).image P.edge

theorem p_ne_succ {i : ℕ} (hi : i + 1 < P.n) : P.p i ≠ P.p (i + 1) := fun h => by
  have := P.inj i (i + 1) (by omega) hi h
  omega

theorem edge_inj {i j : ℕ} (hi : i + 1 < P.n) (hj : j + 1 < P.n) (h : P.edge i = P.edge j) :
    i = j := by
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact P.inj i j (by omega) (by omega) h1
  · have := P.inj i (j + 1) (by omega) hj h1
    have := P.inj (i + 1) j hi (by omega) h2
    omega

theorem mem_edge_iff {i : ℕ} {v : V} : v ∈ P.edge i ↔ v = P.p i ∨ v = P.p (i + 1) :=
  Sym2.mem_iff

theorem edge_mem_of_odd {i : ℕ} (hi : i + 1 < P.n) (ho : Odd i) : P.edge i ∈ M :=
  P.odd_mem i hi ho

/-- The edges `e₁₂, e₃₄, …` of an augmenting path are not in `M`. -/
theorem edge_notMem_of_even (hM : IsMatching E M) {i : ℕ} (hi : i + 1 < P.n) (he : Even i) :
    P.edge i ∉ M := by
  intro hmem
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact P.start (mem_cover.mpr ⟨_, hmem, Sym2.mem_mk_left _ _⟩)
  · have ho : Odd (i - 1) := by
      rcases he with ⟨k, rfl⟩
      exact ⟨k - 1, by omega⟩
    have hprev := P.edge_mem_of_odd (i := i - 1) (by omega) ho
    have heq := hM.disjoint _ hprev _ hmem (P.p i)
      (by rw [mem_edge_iff]; right; congr 1; omega) (Sym2.mem_mk_left _ _)
    have := P.edge_inj (by omega) hi heq
    omega

/-- Every edge of `M` meeting the path is one of the path's matched edges. -/
theorem mem_oddEdges_of_mem (hM : IsMatching E M) {f : Sym2 V} (hf : f ∈ M) {k : ℕ}
    (hk : k < P.n) (hv : P.p k ∈ f) : f ∈ P.oddEdges := by
  have hmemOdd : ∀ i, i + 1 < P.n → Odd i → P.edge i ∈ P.oddEdges := fun i hi ho =>
    mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), ho⟩, rfl⟩
  by_cases hlast : k = P.n - 1
  · subst hlast
    have hf' := P.last_mate f hf hv
    have h2 : P.n - 2 + 1 = P.n - 1 := by have := P.two_le; omega
    have hedge : f = P.edge (P.n - 2) := by rw [hf', edge, h2]
    rcases Nat.even_or_odd (P.n - 2) with he | ho
    · exact absurd (hedge ▸ hf) (P.edge_notMem_of_even hM (by omega) he)
    · exact hedge ▸ hmemOdd _ (by omega) ho
  · rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact absurd (mem_cover.mpr ⟨f, hf, hv⟩) P.start
    · rcases Nat.even_or_odd k with he | ho
      · have ho : Odd (k - 1) := by
          rcases he with ⟨m, rfl⟩
          exact ⟨m - 1, by omega⟩
        have hk1 : k - 1 + 1 = k := by omega
        have hprev := P.edge_mem_of_odd (i := k - 1) (by omega) ho
        have heq := hM.disjoint _ hprev _ hf (P.p k) (by rw [mem_edge_iff, hk1]; right; rfl) hv
        exact heq ▸ hmemOdd _ (by omega) ho
      · have hnext := P.edge_mem_of_odd (i := k) (by omega) ho
        have heq := hM.disjoint _ hnext _ hf (P.p k) (Sym2.mem_mk_left _ _) hv
        exact heq ▸ hmemOdd _ (by omega) ho

theorem oddEdges_subset : P.oddEdges ⊆ M := by
  intro f hf
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hf
  obtain ⟨hi, ho⟩ := mem_filter.mp hi
  exact P.edge_mem_of_odd (by have := mem_range.mp hi; omega) ho

theorem disjoint_evenEdges (hM : IsMatching E M) : Disjoint M P.evenEdges := by
  rw [Finset.disjoint_right]
  intro f hf
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hf
  obtain ⟨hi, he⟩ := mem_filter.mp hi
  exact P.edge_notMem_of_even hM (by have := mem_range.mp hi; omega) he

/-- **Subroutine 17.1.** Swap the matched and unmatched edges of the path. -/
def reverse : Finset (Sym2 V) := (M \ P.oddEdges) ∪ P.evenEdges

/-- Reversing an augmenting path yields a matching. -/
theorem reverse_isMatching (hM : IsMatching E M) : IsMatching E P.reverse := by
  have hev : ∀ g ∈ P.evenEdges, ∃ i, i + 1 < P.n ∧ Even i ∧ g = P.edge i := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    exact ⟨i, by have := mem_range.mp hi; omega, he, rfl⟩
  refine ⟨?_, ?_⟩
  · intro f hf
    rcases mem_union.mp hf with hf | hf
    · exact hM.subset (mem_sdiff.mp hf).1
    · obtain ⟨i, hi, -, rfl⟩ := hev f hf
      exact P.adj i hi
  · have mixed : ∀ f ∈ M \ P.oddEdges, ∀ g ∈ P.evenEdges, ∀ v, v ∈ f → v ∉ g := by
      intro f hf g hg v hvf hvg
      obtain ⟨hf, hfo⟩ := mem_sdiff.mp hf
      obtain ⟨i, hi, -, rfl⟩ := hev g hg
      rcases (P.mem_edge_iff).mp hvg with rfl | rfl
      · exact hfo (P.mem_oddEdges_of_mem hM hf (by omega) hvf)
      · exact hfo (P.mem_oddEdges_of_mem hM hf hi hvf)
    intro f hf g hg v hvf hvg
    rcases mem_union.mp hf with hf | hf <;> rcases mem_union.mp hg with hg | hg
    · exact hM.disjoint f (mem_sdiff.mp hf).1 g (mem_sdiff.mp hg).1 v hvf hvg
    · exact absurd hvg (mixed f hf g hg v hvf)
    · exact absurd hvf (mixed g hg f hf v hvg)
    · obtain ⟨i, hi, hie, rfl⟩ := hev f hf
      obtain ⟨j, hj, hje, rfl⟩ := hev g hg
      rcases (P.mem_edge_iff).mp hvf with rfl | rfl <;>
        rcases (P.mem_edge_iff).mp hvg with h | h
      · rw [P.inj i j (by omega) (by omega) h]
      · have := P.inj i (j + 1) (by omega) hj h
        subst this
        exact absurd hie (by simpa [Nat.even_add_one] using hje)
      · have := P.inj (i + 1) j hi (by omega) h
        subst this
        exact absurd hje (by simpa [Nat.even_add_one] using hie)
      · have := P.inj (i + 1) (j + 1) hi hj h
        rw [show i = j by omega]

/-- Every edge of the reversed matching is an edge of `M` or of the path. Hence it is tight
whenever all edges of `M` and of the path are tight. -/
theorem reverse_tight (w : Sym2 V → ℚ) (hMt : ∀ e ∈ M, w e = pot x e)
    (hPt : ∀ i, i + 1 < P.n → w (P.edge i) = pot x (P.edge i)) :
    ∀ e ∈ P.reverse, w e = pot x e := by
  intro e he
  rcases mem_union.mp he with he | he
  · exact hMt e (mem_sdiff.mp he).1
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    exact hPt i (by have := mem_range.mp (mem_filter.mp hi).1; omega)

/-- The alternating sum along a path telescopes. -/
private theorem alt_sum (f : ℕ → ℚ) (m : ℕ) :
    ∑ i ∈ range m, (-1 : ℚ) ^ i * (f i + f (i + 1)) = f 0 + (-1 : ℚ) ^ (m + 1) * f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, pow_succ, pow_succ]
    ring

private theorem sum_even_sub_odd (g : ℕ → ℚ) (m : ℕ) :
    ∑ i ∈ (range m).filter Even, g i - ∑ i ∈ (range m).filter Odd, g i =
      ∑ i ∈ range m, (-1 : ℚ) ^ i * g i := by
  rw [← sum_filter_add_sum_filter_not (range m) Even (fun i => (-1 : ℚ) ^ i * g i)]
  have h1 : ∑ i ∈ (range m).filter Even, (-1 : ℚ) ^ i * g i =
      ∑ i ∈ (range m).filter Even, g i :=
    sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2.neg_one_pow, one_mul]
  have h2 : ∑ i ∈ (range m).filter (fun i => ¬ Even i), (-1 : ℚ) ^ i * g i =
      -∑ i ∈ (range m).filter Odd, g i := by
    rw [← sum_neg_distrib]
    refine sum_congr (by ext i; simp [Nat.not_even_iff_odd]) fun i hi => ?_
    rw [(mem_filter.mp hi).2.neg_one_pow]
    ring
  rw [h1, h2]
  ring

theorem sum_image_edge (g : Sym2 V → ℚ) (q : ℕ → Prop) [DecidablePred q] :
    ∑ e ∈ ((range (P.n - 1)).filter q).image P.edge, g e =
      ∑ i ∈ (range (P.n - 1)).filter q, g (P.edge i) := by
  refine sum_image fun i hi j hj h => P.edge_inj ?_ ?_ h
  · have := mem_range.mp (mem_filter.mp hi).1; omega
  · have := mem_range.mp (mem_filter.mp hj).1; omega

/-- **Weight gain of Subroutine 17.1.** If every edge of the augmenting path is tight, then
reversing it increases the weight of the matching by exactly `x₁ + xₙ`. -/
theorem weight_reverse (hM : IsMatching E M) (w : Sym2 V → ℚ)
    (hPt : ∀ i, i + 1 < P.n → w (P.edge i) = pot x (P.edge i)) :
    weight w P.reverse = weight w M + x (P.p 0) + x (P.p (P.n - 1)) := by
  have hn := P.two_le
  have hsplit : weight w P.reverse =
      weight w M - ∑ e ∈ P.oddEdges, w e + ∑ e ∈ P.evenEdges, w e := by
    rw [weight, reverse, sum_union ((P.disjoint_evenEdges hM).mono_left sdiff_subset),
      sum_sdiff_eq_sub P.oddEdges_subset, weight]
  have htel : ∑ e ∈ P.evenEdges, w e - ∑ e ∈ P.oddEdges, w e =
      x (P.p 0) + (-1 : ℚ) ^ P.n * x (P.p (P.n - 1)) := by
    rw [evenEdges, oddEdges, P.sum_image_edge, P.sum_image_edge, sum_even_sub_odd]
    rw [sum_congr rfl fun i hi => by
      rw [hPt i (by have := mem_range.mp hi; omega), edge,
        pot_mk x (P.p_ne_succ (by have := mem_range.mp hi; omega))]]
    rw [alt_sum (fun i => x (P.p i)) (P.n - 1)]
    have : P.n - 1 + 1 = P.n := by omega
    rw [this]
  rcases Nat.even_or_odd P.n with he | ho
  · rw [he.neg_one_pow, one_mul] at htel
    linarith
  · rw [ho.neg_one_pow] at htel
    have hz : x (P.p (P.n - 1)) = 0 := by
      rcases P.last with hun | hz
      · have hodd : Odd (P.n - 2) := by
          rcases ho with ⟨k, hk⟩
          exact ⟨k - 1, by omega⟩
        have h2 : P.n - 2 + 1 = P.n - 1 := by omega
        exact absurd (mem_cover.mpr ⟨_, P.edge_mem_of_odd (i := P.n - 2) (by omega) hodd,
          by rw [mem_edge_iff, h2]; right; rfl⟩) hun
      · exact hz
    rw [hz] at htel ⊢
    linarith

/-- With nonnegative vertex weights the reversal never decreases the weight. -/
theorem weight_le_reverse (hM : IsMatching E M) (w : Sym2 V → ℚ) (hx : ∀ v, 0 ≤ x v)
    (hPt : ∀ i, i + 1 < P.n → w (P.edge i) = pot x (P.edge i)) :
    weight w M ≤ weight w P.reverse := by
  rw [P.weight_reverse hM w hPt]
  linarith [hx (P.p 0), hx (P.p (P.n - 1))]

theorem card_filter_even (m : ℕ) : ((range m).filter Even).card = (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), ih]
      rcases h with ⟨k, rfl⟩
      omega
    · rw [ih]
      rcases Nat.not_even_iff_odd.mp h with ⟨k, rfl⟩
      omega

theorem card_filter_odd (m : ℕ) : ((range m).filter Odd).card = m / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), ih]
      rcases h with ⟨k, rfl⟩
      omega
    · rw [ih]
      rcases Nat.not_odd_iff_even.mp h with ⟨k, rfl⟩
      omega

theorem card_reverse_add (hM : IsMatching E M) :
    P.reverse.card + ((range (P.n - 1)).filter Odd).card =
      M.card + ((range (P.n - 1)).filter Even).card := by
  have hodd : P.oddEdges.card = ((range (P.n - 1)).filter Odd).card :=
    card_image_of_injOn fun i hi j hj h => P.edge_inj
      (by have := mem_range.mp (mem_filter.mp hi).1; omega)
      (by have := mem_range.mp (mem_filter.mp hj).1; omega) h
  have heven : P.evenEdges.card = ((range (P.n - 1)).filter Even).card :=
    card_image_of_injOn fun i hi j hj h => P.edge_inj
      (by have := mem_range.mp (mem_filter.mp hi).1; omega)
      (by have := mem_range.mp (mem_filter.mp hj).1; omega) h
  rw [← hodd, ← heven, reverse,
    card_union_of_disjoint ((P.disjoint_evenEdges hM).mono_left sdiff_subset),
    card_sdiff_of_subset P.oddEdges_subset]
  have := card_le_card P.oddEdges_subset
  omega

/-- An augmenting path ending at an unmatched vertex has an even number of vertices. -/
theorem even_n (hlast : P.p (P.n - 1) ∉ cover M) : Even P.n := by
  have hn := P.two_le
  by_contra ho
  rw [Nat.not_even_iff_odd] at ho
  have hodd : Odd (P.n - 2) := by
    rcases ho with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  have h2 : P.n - 2 + 1 = P.n - 1 := by omega
  exact hlast (mem_cover.mpr ⟨_, P.edge_mem_of_odd (i := P.n - 2) (by omega) hodd,
    by rw [mem_edge_iff, h2]; right; rfl⟩)

/-- If the last vertex of the augmenting path is unmatched, reversal adds one edge
(the easy half of Berge's theorem). -/
theorem card_reverse (hM : IsMatching E M) (hlast : P.p (P.n - 1) ∉ cover M) :
    P.reverse.card = M.card + 1 := by
  have hn := P.two_le
  have heven := P.even_n hlast
  have := P.card_reverse_add hM
  rw [card_filter_even, card_filter_odd] at this
  rcases heven with ⟨k, hk⟩
  omega

/-- An augmenting path stays augmenting in a larger graph. -/
def mono {E' : Finset (Sym2 V)} (h : E ⊆ E') : AugPath E' M x :=
  { P with adj := fun i hi => h (P.adj i hi) }

end AugPath

end Augmenting

/-! ### Berge's theorem -/

section Berge

/-- An alternating path from `u` with `n` vertices: its edges `0, 2, 4, …` lie in `M'` and
its edges `1, 3, 5, …` lie in `M`. -/
structure AltPath (M M' : Finset (Sym2 V)) (u : V) (n : ℕ) where
  /-- The vertices. -/
  p : ℕ → V
  zero : p 0 = u
  inj : ∀ i j, i < n → j < n → p i = p j → i = j
  even_mem : ∀ i, i + 1 < n → Even i → s(p i, p (i + 1)) ∈ M'
  odd_mem : ∀ i, i + 1 < n → Odd i → s(p i, p (i + 1)) ∈ M

namespace AltPath

variable {M M' : Finset (Sym2 V)} {u : V} {n : ℕ}

/-- The path consisting of `u` alone. -/
def single (M M' : Finset (Sym2 V)) (u : V) : AltPath M M' u 1 where
  p _ := u
  zero := rfl
  inj i j hi hj _ := by omega
  even_mem i hi _ := by omega
  odd_mem i hi _ := by omega

omit [DecidableEq V] in
theorem n_le_card [Fintype V] (W : AltPath M M' u n) : n ≤ Fintype.card V := by
  have h := Finset.card_le_card_of_injOn W.p (s := range n) (t := univ)
    (fun i _ => mem_coe.mpr (mem_univ _))
    (fun i hi j hj h => W.inj i j (mem_range.mp hi) (mem_range.mp hj) h)
  simpa using h

/-- Extend an alternating path by a new vertex `y` along an edge of the right matching. -/
def extend (W : AltPath M M' u n) (hn : 1 ≤ n) {y : V} (hy : ∀ i < n, W.p i ≠ y)
    (hedge : s(W.p (n - 1), y) ∈ (if Even (n - 1) then M' else M)) :
    AltPath M M' u (n + 1) where
  p i := if i = n then y else W.p i
  zero := by simp only [show (0 : ℕ) ≠ n by omega, ite_false]; exact W.zero
  inj i j hi hj h := by
    by_cases hin : i = n <;> by_cases hjn : j = n
    · omega
    · simp only [hin, hjn, ite_true, ite_false] at h
      exact absurd h.symm (hy j (by omega))
    · simp only [hin, hjn, ite_true, ite_false] at h
      exact absurd h (hy i (by omega))
    · simp only [hin, hjn, ite_false] at h
      exact W.inj i j (by omega) (by omega) h
  even_mem i hi he := by
    by_cases h : i + 1 = n
    · have hi' : i = n - 1 := by omega
      simp only [h, show i ≠ n by omega, ite_true, ite_false]
      subst hi'
      simpa [he] using hedge
    · simp only [show i ≠ n by omega, h, ite_false]
      exact W.even_mem i (by omega) he
  odd_mem i hi ho := by
    by_cases h : i + 1 = n
    · have hi' : i = n - 1 := by omega
      simp only [h, show i ≠ n by omega, ite_true, ite_false]
      subst hi'
      simpa [Nat.not_even_iff_odd.mpr ho] using hedge
    · simp only [show i ≠ n by omega, h, ite_false]
      exact W.odd_mem i (by omega) ho

end AltPath

/-- **Lifting an augmenting path.** Let `N ⊆ M` and `N' ⊆ M'` be matchings, with no vertex
of an edge in `M \ N` covered by `N'`. An augmenting path for `N` in `N ∪ N'` that ends at an
unmatched vertex is an augmenting path for `M` in `M ∪ M'`. -/
theorem AugPath.lift {M M' N N' : Finset (Sym2 V)} {x : V → ℚ} (hNm : IsMatching (N ∪ N') N)
    (hN : N ⊆ M) (hN' : N' ⊆ M') (hdisj : Disjoint (cover (M \ N)) (cover N'))
    (P : AugPath (N ∪ N') N x) (hlast : P.p (P.n - 1) ∉ cover N) :
    ∃ Q : AugPath (M ∪ M') M x, Q.p (Q.n - 1) ∉ cover M := by
  have hn := P.two_le
  have notM : ∀ {v}, v ∉ cover N → v ∈ cover N' → v ∉ cover M := by
    intro v hvN hvN' hvM
    obtain ⟨f, hf, hvf⟩ := mem_cover.mp hvM
    by_cases hfN : f ∈ N
    · exact hvN (mem_cover.mpr ⟨f, hfN, hvf⟩)
    · exact Finset.disjoint_left.mp hdisj (mem_cover.mpr ⟨f, mem_sdiff.mpr ⟨hf, hfN⟩, hvf⟩) hvN'
  have inN' : ∀ i, i + 1 < P.n → Even i → P.edge i ∈ N' := by
    intro i hi he
    rcases mem_union.mp (P.adj i hi) with h | h
    · exact absurd h (P.edge_notMem_of_even hNm hi he)
    · exact h
  have h0 : P.p 0 ∉ cover M := notM P.start
    (mem_cover.mpr ⟨_, inN' 0 (by omega) ⟨0, rfl⟩, Sym2.mem_mk_left _ _⟩)
  have heven := P.even_n hlast
  have hl : P.p (P.n - 1) ∉ cover M := by
    have h2 : P.n - 2 + 1 = P.n - 1 := by omega
    refine notM hlast (mem_cover.mpr ⟨_, inN' (P.n - 2) (by omega) ?_, ?_⟩)
    · rcases heven with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    · rw [AugPath.mem_edge_iff, h2]; right; rfl
  exact ⟨
    { n := P.n
      p := P.p
      two_le := P.two_le
      inj := P.inj
      adj := fun i hi => union_subset_union hN hN' (P.adj i hi)
      start := h0
      last := Or.inl hl
      odd_mem := fun i hi ho => hN (P.odd_mem i hi ho)
      last_mate := fun e he hv => absurd (mem_cover.mpr ⟨e, he, hv⟩) hl }, hl⟩

private theorem isMatching_union_left {E M M' : Finset (Sym2 V)} (h : IsMatching E M) :
    IsMatching (M ∪ M') M :=
  ⟨subset_union_left, h.disjoint⟩

set_option linter.longDeclaration false in
/-- **The hard half of Berge's theorem.** If a matching `M'` is larger than `M`, there is an
augmenting path for `M`, alternating between edges of `M'` and of `M`, from an unmatched
vertex to an unmatched vertex. -/
theorem exists_augPath_of_card_lt [Finite V] {E : Finset (Sym2 V)} (hE : Loopless E)
    (x : V → ℚ) : ∀ (k : ℕ) (M M' : Finset (Sym2 V)), M.card + M'.card = k →
      IsMatching E M → IsMatching E M' → M.card < M'.card →
      ∃ P : AugPath (M ∪ M') M x, P.p (P.n - 1) ∉ cover M := by
  have := Fintype.ofFinite V
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro M M' hk hM hM' hlt
  by_cases hcommon : ∃ e, e ∈ M ∧ e ∈ M'
  · -- remove an edge common to both matchings
    obtain ⟨e, heM, heM'⟩ := hcommon
    have hcN := card_erase_of_mem heM
    have hcN' := card_erase_of_mem heM'
    have hpos : 0 < M.card := card_pos.mpr ⟨e, heM⟩
    have hlt' : (M.erase e).card < (M'.erase e).card := by omega
    have hsum : (M.erase e).card + (M'.erase e).card < k := by omega
    obtain ⟨P, hP⟩ := ih _ hsum (M.erase e) (M'.erase e) rfl (hM.mono (erase_subset _ _))
      (hM'.mono (erase_subset _ _)) hlt'
    refine AugPath.lift (isMatching_union_left (hM.mono (erase_subset _ _))) (erase_subset _ _)
      (erase_subset _ _) ?_ P hP
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨f, hf, hvf⟩ := mem_cover.mp hv
    obtain ⟨g, hg, hvg⟩ := mem_cover.mp hv'
    have hfe : f = e := by
      obtain ⟨hfM, hfN⟩ := mem_sdiff.mp hf
      by_contra hne
      exact hfN (mem_erase.mpr ⟨hne, hfM⟩)
    subst hfe
    exact (mem_erase.mp hg).1 (hM'.disjoint g (mem_erase.mp hg).2 f heM' v hvg hvf)
  push Not at hcommon
  -- a vertex matched by `M'` but not by `M`
  have hcov : (cover M).card < (cover M').card := by
    rw [card_cover hE hM, card_cover hE hM']
    omega
  obtain ⟨u, huM', huM⟩ := exists_mem_notMem_of_card_lt_card hcov
  obtain ⟨g₀, hg₀, hug₀⟩ := mem_cover.mp huM'
  have hloop : ∀ {a b : V}, s(a, b) ∈ M ∪ M' → a ≠ b := by
    intro a b h hab
    rcases mem_union.mp h with h | h
    · exact hE _ (hM.subset h) (Sym2.mk_isDiag_iff.mpr hab)
    · exact hE _ (hM'.subset h) (Sym2.mk_isDiag_iff.mpr hab)
  -- the longest alternating path from `u`
  classical
  let Q : ℕ → Prop := fun n => Nonempty (AltPath M M' u n)
  have hQ2 : Q 2 := by
    have hg₀' : s(u, Sym2.Mem.other hug₀) ∈ M' := (Sym2.other_spec hug₀).symm ▸ hg₀
    refine ⟨(AltPath.single M M' u).extend le_rfl (y := Sym2.Mem.other hug₀) ?_ ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst this
      exact hloop (mem_union_right _ hg₀')
    · simpa [AltPath.single] using hg₀'
  have hbound : ∀ n, Q n → n ≤ Fintype.card V := fun n ⟨W⟩ => W.n_le_card
  set N := Nat.findGreatest Q (Fintype.card V) with hNdef
  have hQN : Q N := Nat.findGreatest_spec (hbound 2 hQ2) hQ2
  have hN2 : 2 ≤ N := Nat.le_findGreatest (hbound 2 hQ2) hQ2
  have hmax : ∀ {m}, Q m → m ≤ N := fun {m} hm => Nat.le_findGreatest (hbound m hm) hm
  obtain ⟨W⟩ := hQN
  have hz : N - 1 < N := by omega
  -- the matched edge of `M` at an interior vertex lies on the path
  have mEdge : ∀ j, 1 ≤ j → j + 1 < N → ∃ i, Odd i ∧ i + 1 < N ∧ (i = j ∨ i + 1 = j) := by
    intro j hj1 hj
    rcases Nat.even_or_odd j with he | ho
    · refine ⟨j - 1, ?_, by omega, .inr (by omega)⟩
      rcases he with ⟨r, rfl⟩
      exact ⟨r - 1, by omega⟩
    · exact ⟨j, ho, hj, .inl rfl⟩
  have m'Edge : ∀ j, j + 1 < N → ∃ i, Even i ∧ i + 1 < N ∧ (i = j ∨ i + 1 = j) := by
    intro j hj
    rcases Nat.even_or_odd j with he | ho
    · exact ⟨j, he, hj, .inl rfl⟩
    · refine ⟨j - 1, ?_, by omega, .inr (by rcases ho with ⟨r, rfl⟩; omega)⟩
      rcases ho with ⟨r, rfl⟩
      exact ⟨r, by omega⟩
  have memEdge : ∀ {i j}, (i = j ∨ i + 1 = j) → W.p j ∈ s(W.p i, W.p (i + 1)) := by
    rintro i j (rfl | rfl)
    · exact Sym2.mem_mk_left _ _
    · exact Sym2.mem_mk_right _ _
  have endIdx : ∀ {i}, i + 1 < N → W.p (N - 1) ∈ s(W.p i, W.p (i + 1)) → i + 1 = N - 1 := by
    intro i hi h
    rcases Sym2.mem_iff.mp h with h | h
    · have := W.inj (N - 1) i hz (by omega) h; omega
    · exact (W.inj (N - 1) (i + 1) hz hi h).symm
  rcases Nat.even_or_odd N with hNe | hNo
  · -- the path ends with an edge of `M'`
    by_cases hzM : W.p (N - 1) ∈ cover M
    · exfalso
      obtain ⟨f, hf, hzf⟩ := mem_cover.mp hzM
      set y := Sym2.Mem.other hzf
      have hfy : s(W.p (N - 1), y) = f := Sym2.other_spec hzf
      have hy : ∀ i < N, W.p i ≠ y := by
        intro j hj hjy
        have hyf : W.p j ∈ f := by rw [hjy, ← hfy]; exact Sym2.mem_mk_right _ _
        by_cases hjz : j = N - 1
        · subst hjz
          exact hloop (mem_union_left _ (hfy ▸ hf)) hjy
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact huM (mem_cover.mpr ⟨f, hf, W.zero ▸ hyf⟩)
        obtain ⟨i, hio, hi, hij⟩ := mEdge j hj0 (by omega)
        have hfe := hM.disjoint f hf _ (W.odd_mem i hi hio) (W.p j) hyf (memEdge hij)
        have := endIdx hi (hfe ▸ hzf)
        rcases hNe with ⟨r, hr⟩
        rcases hio with ⟨t, ht⟩
        omega
      have hedge : s(W.p (N - 1), y) ∈ (if Even (N - 1) then M' else M) := by
        have hodd : ¬ Even (N - 1) := by
          rcases hNe with ⟨r, hr⟩; rw [Nat.not_even_iff_odd]; exact ⟨r - 1, by omega⟩
        simpa [hodd, hfy] using hf
      have := hmax ⟨W.extend (by omega) hy hedge⟩
      omega
    · have hadj : ∀ i, i + 1 < N → s(W.p i, W.p (i + 1)) ∈ M ∪ M' := by
        intro i hi
        rcases Nat.even_or_odd i with he | ho
        · exact mem_union_right _ (W.even_mem i hi he)
        · exact mem_union_left _ (W.odd_mem i hi ho)
      exact ⟨
        { n := N
          p := W.p
          two_le := hN2
          inj := W.inj
          adj := hadj
          start := by rw [W.zero]; exact huM
          last := Or.inl hzM
          odd_mem := W.odd_mem
          last_mate := fun e he hv => absurd (mem_cover.mpr ⟨e, he, hv⟩) hzM }, hzM⟩
  · -- the path ends with an edge of `M`
    have hN3 : 3 ≤ N := by rcases hNo with ⟨r, hr⟩; omega
    by_cases hzM' : W.p (N - 1) ∈ cover M'
    · exfalso
      obtain ⟨g, hg, hzg⟩ := mem_cover.mp hzM'
      set y := Sym2.Mem.other hzg
      have hgy : s(W.p (N - 1), y) = g := Sym2.other_spec hzg
      have hy : ∀ i < N, W.p i ≠ y := by
        intro j hj hjy
        have hyg : W.p j ∈ g := by rw [hjy, ← hgy]; exact Sym2.mem_mk_right _ _
        by_cases hjz : j = N - 1
        · subst hjz
          exact hloop (mem_union_right _ (hgy ▸ hg)) hjy
        obtain ⟨i, hie, hi, hij⟩ := m'Edge j (by omega)
        have hge := hM'.disjoint g hg _ (W.even_mem i hi hie) (W.p j) hyg (memEdge hij)
        have := endIdx hi (hge ▸ hzg)
        rcases hNo with ⟨r, hr⟩
        rcases hie with ⟨t, ht⟩
        omega
      have hedge : s(W.p (N - 1), y) ∈ (if Even (N - 1) then M' else M) := by
        have hev : Even (N - 1) := by rcases hNo with ⟨r, hr⟩; exact ⟨r, by omega⟩
        simpa [hev, hgy] using hg
      have := hmax ⟨W.extend (by omega) hy hedge⟩
      omega
    · -- a balanced alternating path: remove it and recurse
      let edge : ℕ → Sym2 V := fun i => s(W.p i, W.p (i + 1))
      have hinj : ∀ (q : ℕ → Prop) [DecidablePred q],
          Set.InjOn edge ((range (N - 1)).filter q : Set ℕ) := by
        intro q _ i hi j hj h
        have hi := mem_range.mp (mem_filter.mp hi).1
        have hj := mem_range.mp (mem_filter.mp hj).1
        rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact W.inj i j (by omega) (by omega) h1
        · have := W.inj i (j + 1) (by omega) (by omega) h1
          have := W.inj (i + 1) j (by omega) (by omega) h2
          omega
      let PM := ((range (N - 1)).filter Odd).image edge
      let PM' := ((range (N - 1)).filter Even).image edge
      have hPM : PM ⊆ M := by
        intro f hf
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hf
        exact W.odd_mem i (by have := mem_range.mp (mem_filter.mp hi).1; omega)
          (mem_filter.mp hi).2
      have hPM' : PM' ⊆ M' := by
        intro f hf
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hf
        exact W.even_mem i (by have := mem_range.mp (mem_filter.mp hi).1; omega)
          (mem_filter.mp hi).2
      have hPMc : PM.card = ((range (N - 1)).filter Odd).card := card_image_of_injOn (hinj _)
      have hPMc' : PM'.card = ((range (N - 1)).filter Even).card :=
        card_image_of_injOn (hinj _)
      rw [AugPath.card_filter_odd] at hPMc
      rw [AugPath.card_filter_even] at hPMc'
      have hcard : PM.card = PM'.card := by
        rw [hPMc, hPMc']
        rcases hNo with ⟨r, hr⟩
        omega
      have hpos : 1 ≤ PM'.card := by
        rw [hPMc']
        omega
      have c1 := card_sdiff_of_subset hPM
      have c2 := card_sdiff_of_subset hPM'
      have c3 := card_le_card hPM
      have c4 := card_le_card hPM'
      obtain ⟨P, hP⟩ := ih ((M \ PM).card + (M' \ PM').card) (by omega) (M \ PM) (M' \ PM')
        rfl (hM.mono sdiff_subset) (hM'.mono sdiff_subset) (by omega)
      refine AugPath.lift (isMatching_union_left (hM.mono sdiff_subset)) sdiff_subset
        sdiff_subset ?_ P hP
      rw [sdiff_sdiff_right_self, inter_eq_right.mpr hPM, Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨f, hf, hvf⟩ := mem_cover.mp hv
      obtain ⟨g, hg, hvg⟩ := mem_cover.mp hv'
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hf
      have hi' := mem_range.mp (mem_filter.mp hi).1
      have hio := (mem_filter.mp hi).2
      -- `v` is a path vertex other than `u`
      obtain ⟨j, hj, hj1, rfl⟩ : ∃ j, j < N ∧ 1 ≤ j ∧ W.p j = v := by
        rcases Sym2.mem_iff.mp hvf with rfl | rfl
        · exact ⟨i, by omega, by rcases hio with ⟨t, rfl⟩; omega, rfl⟩
        · exact ⟨i + 1, by omega, by omega, rfl⟩
      by_cases hjz : j = N - 1
      · subst hjz
        exact hzM' (mem_cover.mpr ⟨g, (mem_sdiff.mp hg).1, hvg⟩)
      obtain ⟨i', hie, hi'', hij⟩ := m'Edge j (by omega)
      have hge := hM'.disjoint g (mem_sdiff.mp hg).1 _ (W.even_mem i' hi'' hie) (W.p j) hvg
        (memEdge hij)
      exact (mem_sdiff.mp hg).2 (hge ▸ mem_image.mpr ⟨i', mem_filter.mpr
        ⟨mem_range.mpr (by omega), hie⟩, rfl⟩)

/-- **Berge's theorem.** A matching is not of maximum cardinality exactly when it has an
augmenting path between two unmatched vertices. -/
theorem berge [Finite V] {E M : Finset (Sym2 V)} (hE : Loopless E) (hM : IsMatching E M)
    (x : V → ℚ) :
    (∃ M', IsMatching E M' ∧ M.card < M'.card) ↔
      ∃ P : AugPath E M x, P.p (P.n - 1) ∉ cover M := by
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨M', hM', hlt⟩
    obtain ⟨P, hP⟩ := exists_augPath_of_card_lt hE x _ M M' rfl hM hM' hlt
    exact ⟨P.mono (union_subset hM.subset hM'.subset), hP⟩
  · rintro ⟨P, hP⟩
    exact ⟨P.reverse, P.reverse_isMatching hM, by rw [P.card_reverse hM hP]; omega⟩

/-- Berge's theorem in its usual form: a matching has maximum cardinality if and only if it
admits no augmenting path. -/
theorem isMaxCard_iff_no_augPath [Finite V] {E M : Finset (Sym2 V)} (hE : Loopless E)
    (hM : IsMatching E M) (x : V → ℚ) :
    (∀ M', IsMatching E M' → M'.card ≤ M.card) ↔
      ∀ P : AugPath E M x, P.p (P.n - 1) ∈ cover M := by
  have h := berge hE hM x
  constructor
  · intro hmax P
    by_contra hP
    obtain ⟨M', hM', hlt⟩ := h.mpr ⟨P, hP⟩
    exact absurd (hmax M' hM') (not_le.mpr hlt)
  · intro hno M' hM'
    by_contra hlt
    obtain ⟨P, hP⟩ := h.mp ⟨M', hM', not_le.mp hlt⟩
    exact hP (hno P)

end Berge

/-! ### Definition 17.4 and Subroutine 17.5: planted trees -/

section PlantedTree

/-- **Definition 17.4.** A planted tree with root `r` for the matching `M`: outer vertices
`O`, inner vertices `I` and tree edges `T ⊆ E`. Each tree edge joins an outer and an inner
vertex, each inner vertex lies on exactly two tree edges, every vertex except the root is
matched, and a matched edge touching the tree belongs to it. The connectivity and
acyclicity of `T` are not recorded: none of the results below uses them. -/
structure PlantedTree (E M : Finset (Sym2 V)) where
  /-- The root. -/
  r : V
  /-- Outer vertices. -/
  O : Finset V
  /-- Inner vertices. -/
  I : Finset V
  /-- Tree edges. -/
  T : Finset (Sym2 V)
  subset : T ⊆ E
  disj : Disjoint O I
  edge : ∀ e ∈ T, ∃ a ∈ O, ∃ b ∈ I, e = s(a, b)
  inner_two : ∀ v ∈ I, (T.filter (v ∈ ·)).card = 2
  root : r ∈ O
  matched : ∀ v ∈ O ∪ I, v ≠ r → v ∈ cover M
  closed : ∀ e ∈ M, ∀ v ∈ e, v ∈ O ∪ I → e ∈ T

namespace PlantedTree

variable {E M : Finset (Sym2 V)}

/-- The tree consisting of an unmatched root alone. -/
def single (r : V) (hr : r ∉ cover M) : PlantedTree E M where
  r := r
  O := {r}
  I := ∅
  T := ∅
  subset := empty_subset _
  disj := disjoint_empty_right _
  edge := by simp
  inner_two := by simp
  root := mem_singleton_self r
  matched := by simp
  closed e he v hv hvT := by
    simp only [union_empty, mem_singleton] at hvT
    subst hvT
    exact absurd (mem_cover.mpr ⟨e, he, hv⟩) hr

theorem notMem_edge_of_notMem (t : PlantedTree E M) {v : V} (hv : v ∉ t.O ∪ t.I)
    {e : Sym2 V} (he : e ∈ t.T) : v ∉ e := by
  obtain ⟨a, ha, b, hb, rfl⟩ := t.edge e he
  rw [Sym2.mem_iff]
  rintro (rfl | rfl)
  · exact hv (mem_union_left _ ha)
  · exact hv (mem_union_right _ hb)

/-- **Subroutine 17.5, case 2.** A tight edge from an outer vertex `i` to a matched vertex
`j` outside the tree, with mate `k`, grows the planted tree by the inner vertex `j` and the
outer vertex `k`. -/
def grow (t : PlantedTree E M) (hM : IsMatching E M) {i j k : V} (hi : i ∈ t.O)
    (hj : j ∉ t.O ∪ t.I) (hk : k ∉ t.O ∪ t.I) (hjk : j ≠ k) (hij : s(i, j) ∈ E)
    (hmate : s(j, k) ∈ M) : PlantedTree E M where
  r := t.r
  O := insert k t.O
  I := insert j t.I
  T := insert s(i, j) (insert s(j, k) t.T)
  subset := by
    refine insert_subset hij (insert_subset (hM.subset hmate) t.subset)
  disj := by
    rw [disjoint_insert_left, disjoint_insert_right]
    refine ⟨?_, ?_, t.disj⟩
    · simp only [mem_insert, not_or]
      exact ⟨Ne.symm hjk, fun h => hk (mem_union_right _ h)⟩
    · exact fun h => hj (mem_union_left _ h)
  edge := by
    intro e he
    simp only [mem_insert] at he
    rcases he with rfl | rfl | he
    · exact ⟨i, mem_insert_of_mem hi, j, mem_insert_self _ _, rfl⟩
    · exact ⟨k, mem_insert_self _ _, j, mem_insert_self _ _, Sym2.eq_swap⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := t.edge e he
      exact ⟨a, mem_insert_of_mem ha, b, mem_insert_of_mem hb, rfl⟩
  inner_two := by
    have hik : i ≠ k := fun h => hk (h ▸ mem_union_left _ hi)
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · have hT : t.T.filter (v ∈ ·) = ∅ :=
        filter_eq_empty_iff.mpr fun e he => t.notMem_edge_of_notMem hj he
      rw [filter_insert, filter_insert, hT]
      simp only [Sym2.mem_mk_right, Sym2.mem_mk_left, ite_true, insert_empty]
      rw [card_insert_of_notMem, card_singleton]
      simp only [mem_singleton, Sym2.eq_iff]
      rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact hj (h ▸ mem_union_left _ hi)
      · exact hik h
    · have hvi : v ≠ i := fun h => Finset.disjoint_left.mp t.disj (h ▸ hi) hv
      have hvj : v ≠ j := fun h => hj (h ▸ mem_union_right _ hv)
      have hvk : v ≠ k := fun h => hk (h ▸ mem_union_right _ hv)
      rw [filter_insert, filter_insert]
      simp only [Sym2.mem_iff, hvi, hvj, hvk, or_self, ite_false]
      exact t.inner_two v hv
  root := mem_insert_of_mem t.root
  matched := by
    intro v hv hvr
    simp only [mem_union, mem_insert] at hv
    rcases hv with (rfl | hv) | (rfl | hv)
    · exact mem_cover.mpr ⟨_, hmate, Sym2.mem_mk_right _ _⟩
    · exact t.matched v (mem_union_left _ hv) hvr
    · exact mem_cover.mpr ⟨_, hmate, Sym2.mem_mk_left _ _⟩
    · exact t.matched v (mem_union_right _ hv) hvr
  closed := by
    intro e he v hve hv
    simp only [mem_union, mem_insert] at hv
    have hjk' : ∀ u, (u = j ∨ u = k) → u ∈ e → e = s(j, k) := by
      rintro u hu hue
      refine hM.disjoint e he _ hmate u hue ?_
      rcases hu with rfl | rfl
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _
    rcases hv with (rfl | hv) | (rfl | hv)
    · exact mem_insert_of_mem (hjk' v (Or.inr rfl) hve ▸ mem_insert_self _ _)
    · exact mem_insert_of_mem (mem_insert_of_mem (t.closed e he v hve (mem_union_left _ hv)))
    · exact mem_insert_of_mem (hjk' v (Or.inl rfl) hve ▸ mem_insert_self _ _)
    · exact mem_insert_of_mem (mem_insert_of_mem (t.closed e he v hve (mem_union_right _ hv)))

end PlantedTree

end PlantedTree

/-! ### Subroutine 17.4: weight adjustment -/

section Adjust

/-- **Subroutine 17.4**, steps 5–6: lower the outer weights and raise the inner weights
by `Δ`. -/
def adjust (O I : Finset V) (Δ : ℚ) (x : V → ℚ) (v : V) : ℚ :=
  if v ∈ O then x v - Δ else if v ∈ I then x v + Δ else x v

/-- `Δ ≤ Δ₁` keeps the vertex weights nonnegative. -/
theorem adjust_nonneg {O I : Finset V} {Δ : ℚ} {x : V → ℚ} (hx : ∀ v, 0 ≤ x v) (hΔ : 0 ≤ Δ)
    (hΔ₁ : ∀ v ∈ O, Δ ≤ x v) (v : V) : 0 ≤ adjust O I Δ x v := by
  unfold adjust
  split_ifs with h1 h2
  · linarith [hΔ₁ v h1]
  · linarith [hx v]
  · exact hx v

/-- An edge joining an outer and an inner vertex keeps its potential, so the tree edges
stay tight. -/
theorem pot_adjust_of_outer_inner {O I : Finset V} (hOI : Disjoint O I) (Δ : ℚ) (x : V → ℚ)
    {a b : V} (ha : a ∈ O) (hb : b ∈ I) :
    pot (adjust O I Δ x) s(a, b) = pot x s(a, b) := by
  have hab : a ≠ b := fun h => Finset.disjoint_left.mp hOI ha (h ▸ hb)
  have hbO : b ∉ O := fun h => Finset.disjoint_left.mp hOI h hb
  rw [pot_mk _ hab, pot_mk _ hab]
  simp only [adjust, ha, hbO, hb, ite_true, ite_false]
  ring

/-- An edge with no end in the tree keeps its potential. -/
theorem pot_adjust_of_outside {O I : Finset V} (Δ : ℚ) (x : V → ℚ) {e : Sym2 V}
    (he : ∀ v ∈ e, v ∉ O ∪ I) : pot (adjust O I Δ x) e = pot x e := by
  refine sum_congr rfl fun v hv => ?_
  have h := he v (Sym2.mem_toFinset.mp hv)
  simp only [mem_union, not_or] at h
  simp [adjust, h.1, h.2]

/-- After a weight adjustment on a planted tree all tree edges, and indeed all matched edges,
keep their potential. In particular tight matched edges stay tight. -/
theorem PlantedTree.pot_adjust_matched {E M : Finset (Sym2 V)} (t : PlantedTree E M) (Δ : ℚ)
    (x : V → ℚ) {e : Sym2 V} (he : e ∈ M ∨ e ∈ t.T) :
    pot (adjust t.O t.I Δ x) e = pot x e := by
  by_cases hT : e ∈ t.T
  · obtain ⟨a, ha, b, hb, rfl⟩ := t.edge e hT
    exact pot_adjust_of_outer_inner t.disj Δ x ha hb
  · rcases he with he | he
    · exact pot_adjust_of_outside Δ x fun v hv hvT => hT (t.closed e he v hv hvT)
    · exact absurd he hT

/-- **Feasibility after Subroutine 17.4.** Let `Δ ≥ 0`. If `Δ` is at most the slack of every
edge from an outer vertex to a vertex outside the tree, and at most *half* the slack of every
edge joining two outer vertices, then Eq. (17.7) still holds after the adjustment. -/
theorem adjust_feasible {E : Finset (Sym2 V)} (hE : Loopless E) {O I : Finset V} {Δ : ℚ}
    (hΔ : 0 ≤ Δ) {w : Sym2 V → ℚ} {x : V → ℚ}
    (hfeas : ∀ e ∈ E, w e ≤ pot x e)
    (hout : ∀ a b, s(a, b) ∈ E → a ∈ O → b ∉ O → b ∉ I → Δ ≤ pot x s(a, b) - w s(a, b))
    (hOO : ∀ a b, s(a, b) ∈ E → a ∈ O → b ∈ O → 2 * Δ ≤ pot x s(a, b) - w s(a, b)) :
    ∀ e ∈ E, w e ≤ pot (adjust O I Δ x) e := by
  intro e he
  induction e using Sym2.ind with
  | mk a b =>
  have hab : a ≠ b := fun h => hE _ he (Sym2.mk_isDiag_iff.mpr h)
  have hf := hfeas _ he
  have hswap : s(b, a) ∈ E := Sym2.eq_swap ▸ he
  have hout' := hout b a hswap
  have hOO' := hOO b a hswap
  have hout := hout a b he
  have hOO := hOO a b he
  rw [Sym2.eq_swap (a := b)] at hout' hOO'
  rw [pot_mk _ hab] at hf hout hOO hout' hOO' ⊢
  unfold adjust
  by_cases haO : a ∈ O <;> by_cases hbO : b ∈ O
  · simp only [haO, hbO, ite_true]
    linarith [hOO haO hbO]
  · by_cases hbI : b ∈ I
    · simp only [haO, hbO, hbI, ite_true, ite_false]
      linarith
    · simp only [haO, hbO, hbI, ite_true, ite_false]
      linarith [hout haO hbO hbI]
  · by_cases haI : a ∈ I
    · simp only [haO, hbO, haI, ite_true, ite_false]
      linarith
    · simp only [haO, hbO, haI, ite_true, ite_false]
      linarith [hout' hbO haO haI]
  · simp only [haO, hbO, ite_false]
    split_ifs <;> linarith

end Adjust

/-! ### Eqs. (17.8)–(17.9): the edge replacing edges into a collapsed blossom -/

section Collapse

/-- The weight `x'_b = min_{vᵢ ∈ B} xᵢ` of the vertex replacing a blossom `B`. -/
def blossomWeight (B : Finset V) (hB : B.Nonempty) (x : V → ℚ) : ℚ := B.inf' hB x

omit [DecidableEq V] in
theorem blossomWeight_le {B : Finset V} (hB : B.Nonempty) (x : V → ℚ) {v : V} (hv : v ∈ B) :
    blossomWeight B hB x ≤ x v :=
  inf'_le _ hv

/-- Eq. (17.8): the candidate weight `wᵢⱼ - xⱼ + x'_b` for the new edge `e_{ib}` coming from
the edge `e_{ij}`, `vⱼ ∈ B`. -/
def candidate (w : Sym2 V → ℚ) (x : V → ℚ) (xb : ℚ) (i j : V) : ℚ := w s(i, j) - x j + xb

omit [DecidableEq V] in
/-- Whatever candidate is chosen, Eq. (17.7) on the edges `e_{ij}` gives Eq. (17.7) on the
new edge `e_{ib}`. -/
theorem candidate_le {w : Sym2 V → ℚ} {x : V → ℚ} {xb : ℚ} {i j : V}
    (h : w s(i, j) ≤ x i + x j) : candidate w x xb i j ≤ x i + xb := by
  unfold candidate
  linarith

omit [DecidableEq V] in
/-- A tight edge `e_{ij}` gives a candidate making `e_{ib}` tight (Eq. (17.9)). -/
theorem candidate_eq_of_tight {w : Sym2 V → ℚ} {x : V → ℚ} {xb : ℚ} {i j : V}
    (h : w s(i, j) = x i + x j) : candidate w x xb i j = x i + xb := by
  unfold candidate
  linarith

/-- The replacement weight `w'_{ib}` chosen as the **largest** candidate, i.e. from the
collapsed edge of smallest slack. -/
def collapseWeight (w : Sym2 V → ℚ) (x : V → ℚ) (xb : ℚ) (i : V) (J : Finset V)
    (hJ : J.Nonempty) : ℚ :=
  J.sup' hJ (candidate w x xb i)

omit [DecidableEq V] in
/-- Eq. (17.7) is preserved by the collapse. -/
theorem collapse_feasible {w : Sym2 V → ℚ} {x : V → ℚ} {xb : ℚ} {i : V} {J : Finset V}
    (hJ : J.Nonempty) (hfeas : ∀ j ∈ J, w s(i, j) ≤ x i + x j) :
    collapseWeight w x xb i J hJ ≤ x i + xb :=
  sup'_le _ _ fun j hj => candidate_le (hfeas j hj)

omit [DecidableEq V] in
/-- **Eq. (17.9).** If one of the collapsed edges `e_{ij}` is tight, so is the new edge
`e_{ib}`. -/
theorem collapse_tight_of_tight {w : Sym2 V → ℚ} {x : V → ℚ} {xb : ℚ} {i : V} {J : Finset V}
    (hJ : J.Nonempty) (hfeas : ∀ j ∈ J, w s(i, j) ≤ x i + x j) {j : V} (hj : j ∈ J)
    (htight : w s(i, j) = x i + x j) : collapseWeight w x xb i J hJ = x i + xb :=
  le_antisymm (collapse_feasible hJ hfeas)
    ((candidate_eq_of_tight htight).symm.le.trans (le_sup' (candidate w x xb i) hj))

omit [DecidableEq V] in
/-- With Eq. (17.7) in force, a tight replacement edge comes from a tight collapsed edge. -/
theorem collapse_exists_tight {w : Sym2 V → ℚ} {x : V → ℚ} {xb : ℚ} {i : V} {J : Finset V}
    (hJ : J.Nonempty) (htight : collapseWeight w x xb i J hJ = x i + xb) :
    ∃ j ∈ J, w s(i, j) = x i + x j := by
  obtain ⟨j, hj, hmax⟩ := exists_mem_eq_sup' hJ (candidate w x xb i)
  refine ⟨j, hj, ?_⟩
  rw [collapseWeight, hmax, candidate] at htight
  linarith

end Collapse

/-! ### Two places where the printed subroutines need a correction -/

section BookRules

/-- The graph of the weight-adjustment example: a triangle on `0, 1, 2`. -/
def adjustGraph : Finset (Sym2 (Fin 3)) := {s(0, 1), s(1, 2), s(0, 2)}

/-- Edge weights of the weight-adjustment example. -/
def adjustWeight (e : Sym2 (Fin 3)) : ℚ := if e = s(0, 2) then 18 else 10

/-- Vertex weights of the weight-adjustment example. -/
def adjustX : Fin 3 → ℚ := ![10, 0, 10]

theorem adjustMatching_isMatching : IsMatching adjustGraph {s(1, 2)} :=
  ⟨by simp [adjustGraph], by simp⟩

/-- The planted tree `0 — 1 = 2` with root `0`, inner vertex `1` and outer vertex `2`,
obtained from the root by one step of Subroutine 17.5. -/
def adjustTree : PlantedTree adjustGraph {s(1, 2)} :=
  (PlantedTree.single (E := adjustGraph) 0 (by simp [mem_cover])).grow
    adjustMatching_isMatching (i := 0) (j := 1) (k := 2) (by simp [PlantedTree.single])
    (by simp [PlantedTree.single]) (by simp [PlantedTree.single]) (by decide)
    (by simp [adjustGraph]) (by simp)

/-- **The step bound printed in Subroutine 17.4 is too weak.** On the planted tree
`0 — 1 = 2` all tree edges are tight and Eq. (17.7) holds. The step `Δ = 2` satisfies
`Δ ≤ Δ₁` and `Δ ≤ Δ₂` of Eq. (17.10), since every outer vertex has weight `10` and the only
non-tight edge at an outer vertex has slack `2`. Yet after the adjustment the edge joining
the two outer vertices `0` and `2` violates Eq. (17.7). Its slack is used up twice. -/
theorem book_adjust_rule_violates :
    adjustTree.O = {2, 0} ∧ adjustTree.I = {1} ∧
      (∀ e ∈ adjustTree.T, adjustWeight e = pot adjustX e) ∧
      (∀ e ∈ adjustGraph, adjustWeight e ≤ pot adjustX e) ∧
      (∀ v ∈ adjustTree.O, (2 : ℚ) ≤ adjustX v) ∧
      (∀ a b, s(a, b) ∈ adjustGraph → a ∈ adjustTree.O →
        adjustWeight s(a, b) ≠ pot adjustX s(a, b) →
        (2 : ℚ) ≤ pot adjustX s(a, b) - adjustWeight s(a, b)) ∧
      pot (adjust adjustTree.O adjustTree.I 2 adjustX) s(0, 2) < adjustWeight s(0, 2) := by
  have hO : adjustTree.O = {2, 0} := rfl
  have hI : adjustTree.I = {1} := rfl
  have hT : adjustTree.T = {s(0, 1), s(1, 2)} := rfl
  have p01 : pot adjustX s(0, 1) = 10 := by rw [pot_mk _ (by decide)]; simp [adjustX]
  have p12 : pot adjustX s(1, 2) = 10 := by rw [pot_mk _ (by decide)]; simp [adjustX]
  have p02 : pot adjustX s(0, 2) = 20 := by rw [pot_mk _ (by decide)]; simp [adjustX]; norm_num
  have w01 : adjustWeight s(0, 1) = 10 := by simp [adjustWeight]
  have w12 : adjustWeight s(1, 2) = 10 := by simp [adjustWeight]
  have w02 : adjustWeight s(0, 2) = 18 := by simp [adjustWeight]
  refine ⟨hO, hI, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hT]
    simp only [mem_insert, mem_singleton]
    rintro e (rfl | rfl)
    · rw [w01, p01]
    · rw [w12, p12]
  · simp only [adjustGraph, mem_insert, mem_singleton]
    rintro e (rfl | rfl | rfl)
    · rw [w01, p01]
    · rw [w12, p12]
    · rw [w02, p02]; norm_num
  · rw [hO]
    simp only [mem_insert, mem_singleton]
    rintro v (rfl | rfl) <;> norm_num [adjustX]
  · intro a b hab ha hne
    simp only [adjustGraph, mem_insert, mem_singleton] at hab
    rcases hab with h | h | h
    · rw [h, w01, p01] at hne ⊢; exact absurd rfl hne
    · rw [h, w12, p12] at hne ⊢; exact absurd rfl hne
    · rw [h, w02, p02]; norm_num
  · rw [hO, hI, pot_mk _ (by decide), w02]
    simp [adjust, adjustX]
    norm_num

/-- **The collapse rule printed in Subroutine 17.2 breaks Eq. (17.9).** Outside a blossom
`B = {1, 2, 3}` with all vertex weights `1`, vertex `0` has a tight edge to `1` and a
non-tight edge to `2`. Choosing the *lowest* candidate value for the replacing edge, as
printed, makes `e_{0b}` non-tight. The largest candidate (`collapseWeight`) keeps it tight. -/
theorem book_collapse_rule_breaks_tightness :
    let w : Sym2 (Fin 4) → ℚ := fun e => if e = s(0, 1) then 2 else 0
    let x : Fin 4 → ℚ := fun _ => 1
    let B : Finset (Fin 4) := {1, 2, 3}
    let J : Finset (Fin 4) := {1, 2}
    let xb := blossomWeight B ⟨1, by simp [B]⟩ x
    w s(0, 1) = x 0 + x 1 ∧ (∀ j ∈ J, w s(0, j) ≤ x 0 + x j) ∧
      J.inf' ⟨1, by simp [J]⟩ (candidate w x xb 0) < x 0 + xb ∧
      collapseWeight w x xb 0 J ⟨1, by simp [J]⟩ = x 0 + xb := by
  intro w x B J xb
  have hxb : xb = 1 := by
    simp only [xb, blossomWeight, x]
    exact inf'_const _ _
  have hfeas : ∀ j ∈ J, w s(0, j) ≤ x 0 + x j := by
    simp only [J, mem_insert, mem_singleton]
    rintro j (rfl | rfl) <;> norm_num [w, x]
  refine ⟨by norm_num [w, x], hfeas, ?_,
    collapse_tight_of_tight (j := 1) _ hfeas (by simp [J]) (by norm_num [w, x])⟩
  rw [hxb]
  calc J.inf' _ (candidate w x 1 0) ≤ candidate w x 1 0 2 := inf'_le _ (by simp [J])
    _ < x 0 + 1 := by norm_num [candidate, w, x, Sym2.eq_iff]

end BookRules

/-! ### §17.2.1: minimum-cost perfect matching from maximum-weight matching -/

section Reduction

variable [Fintype V]

/-- A perfect matching: every vertex is matched. -/
def IsPerfect (E M : Finset (Sym2 V)) : Prop := IsMatching E M ∧ cover M = univ

omit [DecidableEq V] in
theorem two_mul_card_le {E M : Finset (Sym2 V)} (hE : Loopless E) (h : IsMatching E M) :
    2 * M.card ≤ Fintype.card V := by
  classical
  rw [← card_cover hE h]
  exact card_le_univ _

theorem cover_eq_univ_iff {E M : Finset (Sym2 V)} (hE : Loopless E) (h : IsMatching E M) :
    cover M = univ ↔ 2 * M.card = Fintype.card V := by
  rw [← card_cover hE h]
  exact ⟨fun h => h ▸ card_univ, fun h' => eq_univ_of_card _ h'⟩

omit [Fintype V] [DecidableEq V] in
theorem weight_sub {𝕜 : Type*} [CommRing 𝕜] (C : 𝕜) (d : Sym2 V → 𝕜) (M : Finset (Sym2 V)) :
    weight (fun e => C - d e) M = M.card * C - weight d M := by
  simp [weight, sum_sub_distrib, mul_comm]

omit [Fintype V] [DecidableEq V] in
theorem weight_le_card_mul {E M : Finset (Sym2 V)} {d : Sym2 V → ℚ} {D : ℚ}
    (h : IsMatching E M) (hdD : ∀ e ∈ E, d e ≤ D) : weight d M ≤ M.card * D := by
  rw [weight, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun e he => hdD e (h.subset he)

omit [Fintype V] [DecidableEq V] in
theorem weight_nonneg {𝕜 : Type*} [AddCommMonoid 𝕜] [PartialOrder 𝕜] [IsOrderedAddMonoid 𝕜]
    {E M : Finset (Sym2 V)} {d : Sym2 V → 𝕜} (h : IsMatching E M)
    (hd0 : ∀ e ∈ E, 0 ≤ d e) : 0 ≤ weight d M :=
  sum_nonneg fun e he => hd0 e (h.subset he)

/-- **The reduction of §17.2.1.** Suppose the graph has `2k` vertices and a perfect
matching, and edge costs (distances) `0 ≤ d ≤ D`. With weights `C - d` and `C > k D`, the
maximum-weight matchings are exactly the perfect matchings of minimum total cost. -/
theorem isMaxWeight_iff_minCost {E : Finset (Sym2 V)} (hE : Loopless E) {k : ℕ}
    (hcard : Fintype.card V = 2 * k) {d : Sym2 V → ℚ} {D C : ℚ} (hD : 0 ≤ D)
    (hd0 : ∀ e ∈ E, 0 ≤ d e) (hdD : ∀ e ∈ E, d e ≤ D) (hC : k * D < C)
    (hP : ∃ P, IsPerfect E P) (M : Finset (Sym2 V)) :
    IsMaxWeight E (fun e => C - d e) M ↔
      IsPerfect E M ∧ ∀ M', IsPerfect E M' → weight d M ≤ weight d M' := by
  have hC0 : 0 ≤ C := by
    have : (0 : ℚ) ≤ k * D := mul_nonneg (Nat.cast_nonneg k) hD
    linarith
  have perfect_card : ∀ {N}, IsPerfect E N → N.card = k := fun {N} hN => by
    have := (cover_eq_univ_iff hE hN.1).mp hN.2
    omega
  -- a perfect matching is heavier than any other matching
  have key : ∀ {P N}, IsPerfect E P → IsMatching E N → ¬ IsPerfect E N →
      weight (fun e => C - d e) N < weight (fun e => C - d e) P := by
    intro P N hP hN hNP
    have hNk : N.card + 1 ≤ k := by
      have h1 := two_mul_card_le hE hN
      have h2 : 2 * N.card ≠ Fintype.card V := fun h => hNP ⟨hN, (cover_eq_univ_iff hE hN).mpr h⟩
      omega
    have hNk' : (N.card : ℚ) + 1 ≤ k := by exact_mod_cast hNk
    rw [weight_sub, weight_sub, perfect_card hP]
    have h1 := weight_nonneg hN hd0
    have h2 := weight_le_card_mul hP.1 hdD
    rw [perfect_card hP] at h2
    nlinarith
  obtain ⟨P, hP⟩ := hP
  constructor
  · rintro ⟨hM, hmax⟩
    have hMP : IsPerfect E M := by
      by_contra hn
      exact absurd (hmax P hP.1) (not_le.mpr (key hP hM hn))
    refine ⟨hMP, fun M' hM' => ?_⟩
    have := hmax M' hM'.1
    rw [weight_sub, weight_sub, perfect_card hMP, perfect_card hM'] at this
    linarith
  · rintro ⟨hMP, hmin⟩
    refine ⟨hMP.1, fun N hN => ?_⟩
    by_cases hNP : IsPerfect E N
    · rw [weight_sub, weight_sub, perfect_card hMP, perfect_card hNP]
      linarith [hmin N hNP]
    · exact (key hMP hN hNP).le

/-- The edges of the complete graph on `V`. -/
def completeEdges : Finset (Sym2 V) := univ.filter fun e => ¬ e.IsDiag

omit [Fintype V] in
theorem completeEdges_loopless [Fintype V] : Loopless (completeEdges : Finset (Sym2 V)) :=
  fun _ he => (mem_filter.mp he).2

omit [Fintype V] in
/-- Adding an edge between two unmatched vertices. -/
theorem IsMatching.insert {E M : Finset (Sym2 V)} (h : IsMatching E M) {u v : V}
    (hu : u ∉ cover M) (hv : v ∉ cover M) (huv : s(u, v) ∈ E) :
    IsMatching E (insert s(u, v) M) := by
  refine ⟨insert_subset huv h.subset, ?_⟩
  have key : ∀ f ∈ M, ∀ y, y ∈ s(u, v) → y ∈ f → False := by
    intro f hf y hy hyf
    rcases Sym2.mem_iff.mp hy with rfl | rfl
    · exact hu (mem_cover.mpr ⟨f, hf, hyf⟩)
    · exact hv (mem_cover.mpr ⟨f, hf, hyf⟩)
  intro e he f hf y hye hyf
  rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp hf with rfl | hf
  · rfl
  · exact (key f hf y hye hyf).elim
  · exact (key e he y hyf hye).elim
  · exact h.disjoint e he f hf y hye hyf

omit [Fintype V] in
theorem cover_insert {M : Finset (Sym2 V)} {u v : V} :
    cover (insert s(u, v) M) = insert u (insert v (cover M)) := by
  ext y
  simp only [mem_cover, mem_insert, exists_eq_or_imp, Sym2.mem_iff]
  tauto

/-- On a complete graph with an even number of vertices, every matching extends to a perfect
matching whose `C - d` weight is at least as large, provided `d < C` on every edge. -/
theorem exists_perfect_extension (hcard : Even (Fintype.card V)) {d : Sym2 V → ℚ} {C : ℚ}
    (hd : ∀ e ∈ (completeEdges : Finset (Sym2 V)), d e < C) :
    ∀ (m : ℕ) (N : Finset (Sym2 V)), IsMatching completeEdges N →
      (univ \ cover N).card = m → ∃ P, IsPerfect completeEdges P ∧ N ⊆ P ∧
        weight (fun e => C - d e) N ≤ weight (fun e => C - d e) P := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro N hN hm
  by_cases hfull : cover N = univ
  · exact ⟨N, ⟨hN, hfull⟩, subset_rfl, le_rfl⟩
  · have hpar : (univ \ cover N).card + 2 * N.card = Fintype.card V := by
      rw [card_sdiff_of_subset (subset_univ _), card_cover completeEdges_loopless hN, card_univ]
      have := card_le_univ (cover N)
      rw [card_cover completeEdges_loopless hN] at this
      omega
    have hpos : 0 < (univ \ cover N).card := by
      rw [card_pos]
      obtain ⟨u, hu⟩ := not_forall.mp (fun h => hfull (eq_univ_of_forall h))
      exact ⟨u, mem_sdiff.mpr ⟨mem_univ _, hu⟩⟩
    have htwo : 1 < (univ \ cover N).card := by
      rcases hcard with ⟨r, hr⟩
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp htwo
    have hu' := (mem_sdiff.mp hu).2
    have hv' := (mem_sdiff.mp hv).2
    have hedge : s(u, v) ∈ (completeEdges : Finset (Sym2 V)) :=
      mem_filter.mpr ⟨mem_univ _, by simpa using huv⟩
    have hN' := hN.insert hu' hv' hedge
    have hnot : s(u, v) ∉ N := fun h => hu' (mem_cover.mpr ⟨_, h, Sym2.mem_mk_left _ _⟩)
    have hm' : (univ \ cover (insert s(u, v) N)).card = m - 2 := by
      have hc : (insert u (insert v (cover N))).card = (cover N).card + 2 := by
        rw [card_insert_of_notMem (by simp [huv, hu']), card_insert_of_notMem hv']
      have hle := card_le_univ (insert u (insert v (cover N)))
      rw [← hm, card_sdiff_of_subset (subset_univ _), card_sdiff_of_subset (subset_univ _),
        cover_insert, hc]
      rw [hc] at hle
      omega
    obtain ⟨P, hP, hsub, hw⟩ := ih (m - 2) (by omega) _ hN' hm'
    refine ⟨P, hP, (subset_insert _ _).trans hsub, le_trans ?_ hw⟩
    rw [weight, weight, sum_insert hnot]
    linarith [hd _ hedge]

/-- **The reduction on the complete defect graph (§17.2.1).** With an even number of
defects, all pairwise distances below `C` and weights `C - d`, the maximum-weight matchings
of the complete graph are exactly the perfect matchings (pairings) of minimum total
distance. -/
theorem isMaxWeight_complete_iff_minCost (hcard : Even (Fintype.card V)) {d : Sym2 V → ℚ}
    {C : ℚ} (hd : ∀ e ∈ (completeEdges : Finset (Sym2 V)), d e < C)
    (M : Finset (Sym2 V)) :
    IsMaxWeight completeEdges (fun e => C - d e) M ↔
      IsPerfect completeEdges M ∧
        ∀ M', IsPerfect completeEdges M' → weight d M ≤ weight d M' := by
  have perfect_card : ∀ {N}, IsPerfect completeEdges N → 2 * N.card = Fintype.card V :=
    fun {N} hN => (cover_eq_univ_iff completeEdges_loopless hN.1).mp hN.2
  constructor
  · rintro ⟨hM, hmax⟩
    obtain ⟨P, hP, -, -⟩ := exists_perfect_extension hcard hd _ M hM rfl
    have hMP : IsPerfect completeEdges M := by
      by_contra hn
      have hfull : cover M ≠ univ := fun h => hn ⟨hM, h⟩
      obtain ⟨u, hu⟩ := not_forall.mp (fun h => hfull (eq_univ_of_forall h))
      have hpar : (univ \ cover M).card + 2 * M.card = Fintype.card V := by
        rw [card_sdiff_of_subset (subset_univ _), card_cover completeEdges_loopless hM,
          card_univ]
        have := card_le_univ (cover M)
        rw [card_cover completeEdges_loopless hM] at this
        omega
      have hpos : 0 < (univ \ cover M).card :=
        card_pos.mpr ⟨u, mem_sdiff.mpr ⟨mem_univ _, hu⟩⟩
      have htwo : 1 < (univ \ cover M).card := by
        rcases hcard with ⟨r, hr⟩
        omega
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp htwo
      have hedge : s(a, b) ∈ (completeEdges : Finset (Sym2 V)) :=
        mem_filter.mpr ⟨mem_univ _, by simpa using hab⟩
      have hnot : s(a, b) ∉ M :=
        fun h => (mem_sdiff.mp ha).2 (mem_cover.mpr ⟨_, h, Sym2.mem_mk_left _ _⟩)
      have := hmax _ (hM.insert (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2 hedge)
      rw [weight, weight, sum_insert hnot] at this
      linarith [hd _ hedge]
    refine ⟨hMP, fun M' hM' => ?_⟩
    have := hmax M' hM'.1
    have hc : M.card = M'.card := by have := perfect_card hMP; have := perfect_card hM'; omega
    rw [weight_sub, weight_sub, hc] at this
    linarith
  · rintro ⟨hMP, hmin⟩
    refine ⟨hMP.1, fun N hN => ?_⟩
    obtain ⟨P, hP, -, hw⟩ := exists_perfect_extension hcard hd _ N hN rfl
    refine hw.trans ?_
    have hc : P.card = M.card := by have := perfect_card hMP; have := perfect_card hP; omega
    rw [weight_sub, weight_sub, hc]
    linarith [hmin P hP]

end Reduction

/-! ### §17.2.1: matching defects to a boundary -/

section BookBoundary

/-- The graph printed in §17.2.1 for two defects `0, 1` near each other but far from the
rough boundary: each defect is joined to the other and to its own virtual boundary node
(`2` for `0`, `3` for `1`). -/
def bookBoundaryGraph : Finset (Sym2 (Fin 4)) := {s(0, 1), s(0, 2), s(1, 3)}

/-- Distances: the defects are `1` apart and each is `5` from the boundary. -/
def bookBoundaryDist (e : Sym2 (Fin 4)) : ℚ := if e = s(0, 1) then 1 else 5

/-- **The boundary graph printed in §17.2.1 does not reduce decoding to maximum-weight
matching.** With the weights `C - d` and `C = 20` (larger than every distance), no
maximum-weight matching pairs the two defects with each other, although that pairing costs
`1`. The maximum-weight matching sends both defects to the boundary at total cost `10`. -/
theorem book_boundary_graph_fails :
    IsMaxWeight bookBoundaryGraph (fun e => 20 - bookBoundaryDist e) {s(0, 2), s(1, 3)} ∧
      weight bookBoundaryDist {s(0, 1)} < weight bookBoundaryDist {s(0, 2), s(1, 3)} ∧
      ∀ M, IsMaxWeight bookBoundaryGraph (fun e => 20 - bookBoundaryDist e) M →
        s(0, 1) ∉ M := by
  have hloop : Loopless bookBoundaryGraph := by simp [Loopless, bookBoundaryGraph]
  have h02 : s((0 : Fin 4), 2) ≠ s(1, 3) := by decide
  have hM : IsMatching bookBoundaryGraph {s(0, 2), s(1, 3)} := by
    refine ⟨by simp [bookBoundaryGraph], ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro e (rfl | rfl) f (rfl | rfl) v hv hv' <;> try rfl
    all_goals simp [Sym2.mem_iff] at hv hv'; omega
  have hmax : IsMaxWeight bookBoundaryGraph (fun e => 20 - bookBoundaryDist e)
      {s(0, 2), s(1, 3)} := by
    refine isMaxWeight_of_vertex_certificate ![15, 15, 0, 0] hloop hM
      (by intro v; fin_cases v <;> simp) ?_ ?_ ?_
    · simp only [bookBoundaryGraph, mem_insert, mem_singleton]
      rintro e (rfl | rfl | rfl) <;> rw [pot_mk _ (by decide)] <;>
        norm_num [bookBoundaryDist, Sym2.eq_iff]
    · simp only [mem_insert, mem_singleton]
      rintro e (rfl | rfl) <;> rw [pot_mk _ (by decide)] <;>
        norm_num [bookBoundaryDist, Sym2.eq_iff]
    · intro v hv
      exfalso
      apply hv
      fin_cases v <;> simp [mem_cover, Sym2.mem_iff]
  have hw : weight (fun e => 20 - bookBoundaryDist e) {s(0, 2), s(1, 3)} = 30 := by
    rw [weight, sum_pair h02]
    norm_num [bookBoundaryDist, Sym2.eq_iff]
  refine ⟨hmax, ?_, ?_⟩
  · rw [weight, weight, sum_pair h02, sum_singleton]
    norm_num [bookBoundaryDist, Sym2.eq_iff]
  · rintro M ⟨hMm, hMmax⟩ h01
    have hsub : M ⊆ {s(0, 1)} := by
      intro e he
      have heE := hMm.subset he
      simp only [bookBoundaryGraph, mem_insert, mem_singleton] at heE
      rcases heE with rfl | rfl | rfl
      · simp
      · exact absurd (hMm.disjoint _ he _ h01 0 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))
          (by decide)
      · exact absurd (hMm.disjoint _ he _ h01 1 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _))
          (by decide)
    have hMeq : M = {s(0, 1)} := subset_antisymm hsub (singleton_subset_iff.mpr h01)
    have := hMmax _ hM
    rw [hw, hMeq, weight, sum_singleton] at this
    norm_num [bookBoundaryDist] at this

end BookBoundary

section Boundary

variable {D : Type*}

/-- The edge pairing a defect with its own virtual boundary node. -/
def twin (u : D) : Sym2 (D ⊕ D) := s(.inl u, .inr u)

/-- **The corrected boundary graph.** Defects (`inl`) are pairwise joined, each defect is
joined to its own virtual boundary node (`inr`), and the virtual nodes are pairwise joined. -/
def boundaryGraph [Fintype D] [DecidableEq D] : Finset (Sym2 (D ⊕ D)) :=
  (completeEdges.image (Sym2.map Sum.inl) ∪ completeEdges.image (Sym2.map Sum.inr)) ∪
    univ.image twin

/-- Costs on the corrected boundary graph: defect–defect distances, the distance from a
defect to the boundary, and zero between two virtual nodes. -/
def boundaryCostFun {𝕜 : Type*} [Zero 𝕜] (dist : Sym2 D → 𝕜) (bdist : D → 𝕜) :
    D ⊕ D → D ⊕ D → 𝕜
  | .inl a, .inl b => dist s(a, b)
  | .inl a, .inr _ => bdist a
  | .inr _, .inl b => bdist b
  | .inr _, .inr _ => 0

/-- The costs `boundaryCostFun` on unordered pairs. -/
def boundaryCost {𝕜 : Type*} [Zero 𝕜] (dist : Sym2 D → 𝕜) (bdist : D → 𝕜) :
    Sym2 (D ⊕ D) → 𝕜 :=
  Sym2.lift ⟨boundaryCostFun dist bdist, fun a b => by
    rcases a with a | a <;> rcases b with b | b <;> simp [boundaryCostFun, Sym2.eq_swap]⟩

@[simp] theorem boundaryCost_inl {𝕜 : Type*} [Zero 𝕜] (dist : Sym2 D → 𝕜) (bdist : D → 𝕜)
    (e : Sym2 D) :
    boundaryCost dist bdist (e.map Sum.inl) = dist e := by
  induction e using Sym2.ind with
  | mk a b => rfl

@[simp] theorem boundaryCost_inr {𝕜 : Type*} [Zero 𝕜] (dist : Sym2 D → 𝕜) (bdist : D → 𝕜)
    (e : Sym2 D) :
    boundaryCost dist bdist (e.map Sum.inr) = 0 := by
  induction e using Sym2.ind with
  | mk a b => rfl

@[simp] theorem boundaryCost_twin {𝕜 : Type*} [Zero 𝕜] (dist : Sym2 D → 𝕜) (bdist : D → 𝕜)
    (u : D) :
    boundaryCost dist bdist (twin u) = bdist u := rfl

/-- The cost of pairing defects by the matching `P` of the complete defect graph and sending
every unpaired defect to the boundary. -/
def pairingCost {𝕜 : Type*} [AddCommMonoid 𝕜] [Fintype D] [DecidableEq D] (dist : Sym2 D → 𝕜)
    (bdist : D → 𝕜) (P : Finset (Sym2 D)) : 𝕜 :=
  weight dist P + ∑ u ∈ univ \ cover P, bdist u

theorem inl_notMem_map_inr {a : D} {e : Sym2 D} : (Sum.inl a : D ⊕ D) ∉ e.map Sum.inr := by
  simp [Sym2.mem_map]

theorem inr_notMem_map_inl {a : D} {e : Sym2 D} : (Sum.inr a : D ⊕ D) ∉ e.map Sum.inl := by
  simp [Sym2.mem_map]

theorem mem_map_inl {a : D} {e : Sym2 D} : (Sum.inl a : D ⊕ D) ∈ e.map Sum.inl ↔ a ∈ e := by
  simp [Sym2.mem_map]

theorem mem_map_inr {a : D} {e : Sym2 D} : (Sum.inr a : D ⊕ D) ∈ e.map Sum.inr ↔ a ∈ e := by
  simp [Sym2.mem_map]

theorem mem_twin {u : D} {y : D ⊕ D} : y ∈ twin u ↔ y = .inl u ∨ y = .inr u := Sym2.mem_iff

theorem boundaryGraph_loopless [Fintype D] [DecidableEq D] :
    Loopless (boundaryGraph : Finset (Sym2 (D ⊕ D))) := by
  intro e he
  simp only [boundaryGraph, mem_union, mem_image] at he
  rcases he with (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨u, -, rfl⟩
  · rw [Sym2.isDiag_map Sum.inl_injective]; exact completeEdges_loopless e he
  · rw [Sym2.isDiag_map Sum.inr_injective]; exact completeEdges_loopless e he
  · simp [twin]

/-- Lift a pairing of the defects to a perfect matching of the corrected boundary graph:
pair the virtual nodes of paired defects in the same way, and join every unpaired defect to
its own virtual node. -/
def liftPairing [Fintype D] [DecidableEq D] (P : Finset (Sym2 D)) : Finset (Sym2 (D ⊕ D)) :=
  (P.image (Sym2.map Sum.inl) ∪ P.image (Sym2.map Sum.inr)) ∪ (univ \ cover P).image twin

theorem liftPairing_edge [Fintype D] [DecidableEq D] {P : Finset (Sym2 D)} {e : Sym2 (D ⊕ D)}
    (he : e ∈ liftPairing P) {a : D} :
    (Sum.inl a ∈ e → (∃ e₀ ∈ P, a ∈ e₀ ∧ e = e₀.map Sum.inl) ∨ (a ∉ cover P ∧ e = twin a)) ∧
    (Sum.inr a ∈ e → (∃ e₀ ∈ P, a ∈ e₀ ∧ e = e₀.map Sum.inr) ∨ (a ∉ cover P ∧ e = twin a)) := by
  simp only [liftPairing, mem_union, mem_image, mem_sdiff, mem_univ, true_and] at he
  rcases he with (⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩) | ⟨u, hu, rfl⟩
  · exact ⟨fun h => .inl ⟨e₀, he₀, mem_map_inl.mp h, rfl⟩,
      fun h => absurd h inr_notMem_map_inl⟩
  · exact ⟨fun h => absurd h inl_notMem_map_inr,
      fun h => .inl ⟨e₀, he₀, mem_map_inr.mp h, rfl⟩⟩
  · refine ⟨fun h => .inr ?_, fun h => .inr ?_⟩
    · rcases mem_twin.mp h with h | h
      · cases Sum.inl_injective h; exact ⟨hu, rfl⟩
      · cases h
    · rcases mem_twin.mp h with h | h
      · cases h
      · cases Sum.inr_injective h; exact ⟨hu, rfl⟩

/-- The lift of a pairing is a perfect matching of the corrected boundary graph. -/
theorem liftPairing_isPerfect [Fintype D] [DecidableEq D] {P : Finset (Sym2 D)}
    (hP : IsMatching completeEdges P) :
    IsPerfect boundaryGraph (liftPairing P) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he
    simp only [liftPairing, mem_union, mem_image] at he
    simp only [boundaryGraph, mem_union, mem_image]
    rcases he with (⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩) | ⟨u, -, rfl⟩
    · exact .inl (.inl ⟨e₀, hP.subset he₀, rfl⟩)
    · exact .inl (.inr ⟨e₀, hP.subset he₀, rfl⟩)
    · exact .inr ⟨u, mem_univ _, rfl⟩
  · intro e he f hf y hye hyf
    rcases y with a | a
    · rcases (liftPairing_edge he).1 hye with ⟨e₀, he₀, ha, rfl⟩ | ⟨ha, rfl⟩ <;>
        rcases (liftPairing_edge hf).1 hyf with ⟨f₀, hf₀, ha', rfl⟩ | ⟨ha', rfl⟩
      · rw [hP.disjoint e₀ he₀ f₀ hf₀ a ha ha']
      · exact absurd (mem_cover.mpr ⟨e₀, he₀, ha⟩) ha'
      · exact absurd (mem_cover.mpr ⟨f₀, hf₀, ha'⟩) ha
      · rfl
    · rcases (liftPairing_edge he).2 hye with ⟨e₀, he₀, ha, rfl⟩ | ⟨ha, rfl⟩ <;>
        rcases (liftPairing_edge hf).2 hyf with ⟨f₀, hf₀, ha', rfl⟩ | ⟨ha', rfl⟩
      · rw [hP.disjoint e₀ he₀ f₀ hf₀ a ha ha']
      · exact absurd (mem_cover.mpr ⟨e₀, he₀, ha⟩) ha'
      · exact absurd (mem_cover.mpr ⟨f₀, hf₀, ha'⟩) ha
      · rfl
  · refine eq_univ_of_forall fun y => mem_cover.mpr ?_
    rcases y with a | a <;> by_cases ha : a ∈ cover P
    · obtain ⟨e₀, he₀, hae⟩ := mem_cover.mp ha
      exact ⟨e₀.map Sum.inl, mem_union_left _ (mem_union_left _ (mem_image_of_mem _ he₀)),
        mem_map_inl.mpr hae⟩
    · exact ⟨twin a, mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _, ha⟩)),
        Sym2.mem_mk_left _ _⟩
    · obtain ⟨e₀, he₀, hae⟩ := mem_cover.mp ha
      exact ⟨e₀.map Sum.inr, mem_union_left _ (mem_union_right _ (mem_image_of_mem _ he₀)),
        mem_map_inr.mpr hae⟩
    · exact ⟨twin a, mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ _, ha⟩)),
        Sym2.mem_mk_right _ _⟩

/-- The lift of a pairing costs exactly the pairing cost. -/
theorem weight_liftPairing {𝕜 : Type*} [AddCommMonoid 𝕜] [Fintype D] [DecidableEq D]
    (dist : Sym2 D → 𝕜) (bdist : D → 𝕜) (P : Finset (Sym2 D)) :
    weight (boundaryCost dist bdist) (liftPairing P) = pairingCost dist bdist P := by
  have hinjL : Function.Injective (Sym2.map (Sum.inl : D → D ⊕ D)) :=
    Sym2.map.injective Sum.inl_injective
  have hinjR : Function.Injective (Sym2.map (Sum.inr : D → D ⊕ D)) :=
    Sym2.map.injective Sum.inr_injective
  have hinjT : Function.Injective (twin : D → Sym2 (D ⊕ D)) := fun u v h => by
    have : Sum.inl u ∈ twin v := h ▸ Sym2.mem_mk_left _ _
    rcases mem_twin.mp this with h' | h'
    · exact Sum.inl_injective h'
    · cases h'
  have hLR : Disjoint (P.image (Sym2.map Sum.inl)) (P.image (Sym2.map Sum.inr)) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨e₀, -, rfl⟩ := mem_image.mp he
    obtain ⟨f₀, -, hf⟩ := mem_image.mp he'
    induction e₀ using Sym2.ind with
    | mk a b =>
    have : Sum.inl a ∈ f₀.map Sum.inr := hf ▸ Sym2.mem_mk_left _ _
    exact inl_notMem_map_inr this
  have hT : Disjoint (P.image (Sym2.map Sum.inl) ∪ P.image (Sym2.map Sum.inr))
      ((univ \ cover P).image twin) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨u, -, rfl⟩ := mem_image.mp he'
    rcases mem_union.mp he with he | he
    · obtain ⟨e₀, -, he₀⟩ := mem_image.mp he
      exact inr_notMem_map_inl (by rw [he₀]; exact Sym2.mem_mk_right _ _)
    · obtain ⟨e₀, -, he₀⟩ := mem_image.mp he
      exact inl_notMem_map_inr (by rw [he₀]; exact Sym2.mem_mk_left _ _)
  rw [weight, liftPairing, sum_union hT, sum_union hLR, sum_image hinjL.injOn,
    sum_image hinjR.injOn, sum_image hinjT.injOn, pairingCost, weight]
  simp

/-- The pairing of defects read off a matching of the corrected boundary graph. -/
def pullPairing [Fintype D] [DecidableEq D] (M : Finset (Sym2 (D ⊕ D))) : Finset (Sym2 D) :=
  completeEdges.filter fun e => e.map Sum.inl ∈ M

theorem pullPairing_isMatching [Fintype D] [DecidableEq D] {M : Finset (Sym2 (D ⊕ D))}
    (hM : IsMatching boundaryGraph M) :
    IsMatching completeEdges (pullPairing M) := by
  refine ⟨filter_subset _ _, ?_⟩
  intro e he f hf a hae haf
  exact Sym2.map.injective Sum.inl_injective (hM.disjoint _ (mem_filter.mp he).2 _
    (mem_filter.mp hf).2 (Sum.inl a) (mem_map_inl.mpr hae) (mem_map_inl.mpr haf))

/-- A perfect matching of the corrected boundary graph costs at least the pairing cost of
the pairing it induces. -/
theorem pairingCost_pull_le {𝕜 : Type*} [AddCommMonoid 𝕜] [PartialOrder 𝕜]
    [IsOrderedAddMonoid 𝕜] [Fintype D] [DecidableEq D] {dist : Sym2 D → 𝕜} {bdist : D → 𝕜}
    (hd : ∀ e, 0 ≤ dist e)
    (hb : ∀ u, 0 ≤ bdist u) {M : Finset (Sym2 (D ⊕ D))} (hM : IsPerfect boundaryGraph M) :
    pairingCost dist bdist (pullPairing M) ≤ weight (boundaryCost dist bdist) M := by
  set P := pullPairing M
  have hinjL : Function.Injective (Sym2.map (Sum.inl : D → D ⊕ D)) :=
    Sym2.map.injective Sum.inl_injective
  have hinjT : Function.Injective (twin : D → Sym2 (D ⊕ D)) := fun u v h => by
    have : Sum.inl u ∈ twin v := h ▸ Sym2.mem_mk_left _ _
    rcases mem_twin.mp this with h' | h'
    · exact Sum.inl_injective h'
    · cases h'
  have hsubL : P.image (Sym2.map Sum.inl) ⊆ M := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := mem_image.mp he
    exact (mem_filter.mp he₀).2
  have hsubT : (univ \ cover P).image twin ⊆ M := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := mem_image.mp he
    have hu := (mem_sdiff.mp hu).2
    obtain ⟨f, hf, hf'⟩ := mem_cover.mp (hM.2 ▸ mem_univ (Sum.inl u) : Sum.inl u ∈ cover M)
    have hfE := hM.1.subset hf
    simp only [boundaryGraph, mem_union, mem_image] at hfE
    rcases hfE with (⟨e₀, he₀, rfl⟩ | ⟨e₀, -, rfl⟩) | ⟨v, -, rfl⟩
    · exact absurd (mem_cover.mpr ⟨e₀, mem_filter.mpr ⟨he₀, hf⟩, mem_map_inl.mp hf'⟩) hu
    · exact absurd hf' inl_notMem_map_inr
    · rcases mem_twin.mp hf' with h | h
      · cases Sum.inl_injective h; exact hf
      · cases h
  have hdisj : Disjoint (P.image (Sym2.map Sum.inl)) ((univ \ cover P).image twin) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨u, -, rfl⟩ := mem_image.mp he'
    obtain ⟨e₀, -, he₀⟩ := mem_image.mp he
    exact inr_notMem_map_inl (by rw [he₀]; exact Sym2.mem_mk_right _ _)
  have hnonneg : ∀ e ∈ M, 0 ≤ boundaryCost dist bdist e := by
    intro e _
    induction e using Sym2.ind with
    | mk a b => rcases a with a | a <;> rcases b with b | b <;>
        simp [boundaryCost, boundaryCostFun, hd, hb]
  calc pairingCost dist bdist P
      = ∑ e ∈ P.image (Sym2.map Sum.inl) ∪ (univ \ cover P).image twin,
          boundaryCost dist bdist e := by
        rw [sum_union hdisj, sum_image hinjL.injOn, sum_image hinjT.injOn, pairingCost, weight]
        simp
    _ ≤ weight (boundaryCost dist bdist) M :=
        sum_le_sum_of_subset_of_nonneg (union_subset hsubL hsubT) fun e he _ => hnonneg e he

theorem boundaryCost_bounds {dist : Sym2 D → ℚ} {bdist : D → ℚ} {Dmax : ℚ}
    [Fintype D] [DecidableEq D] (hd : ∀ e, 0 ≤ dist e) (hb : ∀ u, 0 ≤ bdist u)
    (hdD : ∀ e, dist e ≤ Dmax) (hbD : ∀ u, bdist u ≤ Dmax) (hD : 0 ≤ Dmax) {e : Sym2 (D ⊕ D)}
    (he : e ∈ boundaryGraph) :
    0 ≤ boundaryCost dist bdist e ∧ boundaryCost dist bdist e ≤ Dmax := by
  simp only [boundaryGraph, mem_union, mem_image] at he
  rcases he with (⟨e₀, -, rfl⟩ | ⟨e₀, -, rfl⟩) | ⟨u, -, rfl⟩
  · simpa using ⟨hd e₀, hdD e₀⟩
  · simpa using hD
  · simpa using ⟨hb u, hbD u⟩

/-- **The corrected reduction with boundaries (§17.2.1).** Let there be `m` defects with
pairwise distances and distances to the boundary in `[0, Dmax]`, and let `C > m Dmax`.
On the corrected boundary graph with weights `C - d`, every maximum-weight matching induces a
pairing of the defects whose cost (distances of paired defects plus distances of the
remaining defects to the boundary) is minimum among all pairings. -/
theorem boundary_maxWeight_minPairing [Fintype D] [DecidableEq D] {dist : Sym2 D → ℚ}
    {bdist : D → ℚ} {Dmax C : ℚ} (hd : ∀ e, 0 ≤ dist e) (hb : ∀ u, 0 ≤ bdist u)
    (hdD : ∀ e, dist e ≤ Dmax) (hbD : ∀ u, bdist u ≤ Dmax) (hD : 0 ≤ Dmax)
    (hC : Fintype.card D * Dmax < C) {M : Finset (Sym2 (D ⊕ D))}
    (hM : IsMaxWeight boundaryGraph (fun e => C - boundaryCost dist bdist e) M)
    (P : Finset (Sym2 D)) (hP : IsMatching completeEdges P) :
    pairingCost dist bdist (pullPairing M) ≤ pairingCost dist bdist P := by
  have hk : Fintype.card (D ⊕ D) = 2 * Fintype.card D := by
    rw [Fintype.card_sum]; ring
  have hb' := fun e (he : e ∈ boundaryGraph) => boundaryCost_bounds hd hb hdD hbD hD he
  obtain ⟨hMP, hmin⟩ := (isMaxWeight_iff_minCost boundaryGraph_loopless hk hD
    (fun e he => (hb' e he).1) (fun e he => (hb' e he).2) hC
    ⟨_, liftPairing_isPerfect (IsMatching.empty _)⟩ M).mp hM
  calc pairingCost dist bdist (pullPairing M) ≤ weight (boundaryCost dist bdist) M :=
        pairingCost_pull_le hd hb hMP
    _ ≤ weight (boundaryCost dist bdist) (liftPairing P) := hmin _ (liftPairing_isPerfect hP)
    _ = pairingCost dist bdist P := weight_liftPairing dist bdist P

end Boundary

end Edmonds
