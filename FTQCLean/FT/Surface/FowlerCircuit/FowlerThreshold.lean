/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls.BadFamily
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Fowler's surface-code matching threshold proof

This file formalizes Austin Fowler's combinatorial path-counting proof of an explicit threshold
for minimum-weight matching decoding of the surface code (`1206.0800v2`, Phys. Rev. Lett. 109,
180502 (2012), eq. `expsup`).

In Fowler's 3D space-time matching graph for a surface code, each interior syndrome vertex has
degree `12` (4 spatial edges, 2 temporal edges, and 6 diagonal space-time hook edges). Because a
minimal logical error chain is a simple (hence non-backtracking) path, once an initial directed
boundary edge is fixed, each subsequent step has at most `Δ - 1 = 11` continuations. Starting from
a boundary of at most `B` directed edges (for Fowler's `n × n` space-time boundary, `B = 3 n²`),
there are at most `B * 11 ^ (m - 1)` non-backtracking walks (and simple paths) of length `m ≥ 1`.

Under local stochastic edge noise at uniform rate `ε`, a logical error path `P` of length `m` can
mislead a minimum-weight matching decoder only if at least `⌈m / 2⌉` of its edges are faulty
(`|P| ≤ 2 * |P ∩ Φ|`). Applying the abstract Peierls bound (`BadFamily.prob_exists_halfFaulty_le`)
with `A = B / (Δ - 1)` and `λ = Δ - 1` yields the geometric tail bound
`(B / (Δ - 1)) * (2 * (Δ - 1) * √ε) ^ d / (1 - 2 * (Δ - 1) * √ε)`. Specializing to `B = 3 n²`,
`Δ = 12`, and `d = n + 1` gives Fowler's eq. `expsup`:
`((3 * n²) / 11) * (22 * √ε) ^ (n + 1) / (1 - 22 * √ε)`,
which decays exponentially to `0` as `n → ∞` whenever `ε < 1 / 484`.

Under Fowler's named circuit-level edge-rate hypothesis `ε ≤ 14 * p / 5`, the convergence
condition `ε < 1 / 484` holds for all physical error rates `p < 5 / 6776 ≈ 7.37898 × 10⁻⁴`
(and at `p = 5 / 6776` under strict `ε < 14 * p / 5`). Note that Fowler's paper rounds the exact
rational bound `5 / 6776 ≈ 7.379 × 10⁻⁴` up to two significant digits as `7.4 × 10⁻⁴`; we prove
the exact rational threshold `p < 5 / 6776`, the certified decimal lower bound
`7.37 × 10⁻⁴ < 5 / 6776`, and the upper bound `5 / 6776 < 7.4 × 10⁻⁴`.

Finally, we explicitly construct Fowler's 3D space-time matching graph `Fowler.surfaceMatchingGraph`
on `Fin L × Fin L × Fin T`, prove that every vertex has degree at most `12` (and interior vertices
have degree exactly `12`), prove the `3 * L * T` boundary-edge bound, and assemble end-to-end
logical failure bounds directly on the concrete 3D graph.

Sources:
* A. G. Fowler, *Proof of finite surface code threshold for matching*, Phys. Rev. Lett. 109,
  180502 (2012) (`1206.0800v2`), p. 2, eq. `expsup` and following paragraph.

## Main definitions

* `SimpleGraph.IsNonBacktrackingWalk`: walk `v : Fin (m + 1) → V` with adjacent consecutive
  vertices and no immediate reversal `v i ≠ v (i + 2)`.
* `SimpleGraph.IsSimplePath`: vertex-injective walk `v : Fin (m + 1) → V`.
* `SimpleGraph.walkSym2Edges`, `SimpleGraph.walkEdgeFinset`: finset of edges traversed by a walk.
* `SimpleGraph.nonBacktrackingWalksFromEdge`, `SimpleGraph.nonBacktrackingWalksFromVertex`,
  `SimpleGraph.nonBacktrackingWalksFromEdges`: finsets of non-backtracking walks of length `m`.
* `Fowler.fowlerOffsets`: the 12 space-time displacement vectors of Fowler's matching graph.
* `Fowler.surfaceMatchingGraph`: concrete 3D space-time matching graph on `Fin L × Fin L × Fin T`.
* `Fowler.surfaceBoundaryEdges`: directed boundary-entering edges (`x = 0 → x = 1`) of
  `surfaceMatchingGraph`.

## Main statements

* `SimpleGraph.IsSimplePath.isNonBacktrackingWalk`: every simple path is non-backtracking.
* `SimpleGraph.card_nonBacktrackingWalk_fromEdge_le`: at most `(Δ - 1) ^ (m - 1)` non-backtracking
  walks of length `m ≥ 1` from a fixed initial edge.
* `SimpleGraph.card_nonBacktrackingWalk_fromVertex_le`: at most `Δ * (Δ - 1) ^ (m - 1)` from a
  fixed starting vertex.
* `SimpleGraph.card_nonBacktrackingWalk_le`: at most `B * (Δ - 1) ^ (m - 1)` from at most `B`
  initial directed edges.
* `SimpleGraph.card_simplePath_fromEdges_le`, `SimpleGraph.card_edgeFamily_of_nonBacktracking_le`:
  corresponding bounds for simple paths and edge-set families.
* `Fowler.prob_logicalFail_le_general`: general matching failure probability bound under local
  stochastic edge noise.
* `Fowler.prob_logicalFail_le_surface`: Fowler's eq. `expsup` bound for `B = 3 n²`, `Δ = 12`,
  `d = n + 1`.
* `Fowler.twentyTwo_mul_sqrt_lt_one_iff`: `22 * √ε < 1 ↔ ε < 1 / 484`.
* `Fowler.exact_threshold_bounds`, `Fowler.exact_threshold_tight_bounds`,
  `Fowler.rounded_74e_neg4_exceeds_threshold`, `Fowler.threshold_exact`,
  `Fowler.threshold_737e_neg6`: exact rational threshold `p < 5 / 6776` (and `p ≤ 7.37 × 10⁻⁴`)
  under `ε ≤ 14 * p / 5`, plus the rounding-gap verification at `7.4 × 10⁻⁴`.
* `Fowler.tendsto_zero_surface`, `Fowler.tendsto_zero_of_lt_exactThreshold`: exponential decay of
  Fowler's bound to `0` as `n → ∞`.
* `Fowler.degree_surfaceMatchingGraph_le_twelve`,
  `Fowler.degree_surfaceMatchingGraph_interior_eq_twelve`: degree bounds on `surfaceMatchingGraph`.
* `Fowler.card_surfaceBoundaryEdges_le`, `Fowler.card_nonBacktrackingWalk_surfaceBoundary_le`: at
  most `3 * L * T` directed boundary edges and `3 * n² * 11 ^ (m - 1)` boundary walks.
* `Fowler.prob_logicalFail_surfaceMatchingGraph_le`,
  `Fowler.prob_logicalFail_surfaceMatchingGraph_boundary_le`,
  `Fowler.prob_crossingSimplePath_surfaceMatchingGraph_le`: end-to-end threshold theorems on the
  concrete 3D surface-code matching graph.
-/

open Finset

/-! ### Non-backtracking walks and simple paths in bounded-degree graphs -/

namespace SimpleGraph

section NonBacktracking

variable {V : Type*}

/-- A walk of length `m` (`m + 1` vertices) in `G` is *non-backtracking* if every consecutive pair
of vertices is adjacent and the walk never immediately reverses an edge (`v i ≠ v (i + 2)`). -/
structure IsNonBacktrackingWalk (G : SimpleGraph V) {m : ℕ} (v : Fin (m + 1) → V) : Prop where
  /-- Every consecutive pair of vertices is joined by an edge of `G`. -/
  adj : ∀ i : Fin m, G.Adj (v i.castSucc) (v i.succ)
  /-- The walk never immediately steps back to the vertex visited two steps earlier. -/
  noBacktrack : ∀ i : Fin (m - 1), v ⟨i.val, by omega⟩ ≠ v ⟨i.val + 2, by omega⟩

instance instDecidableIsNonBacktrackingWalk (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] {m : ℕ} (v : Fin (m + 1) → V) :
    Decidable (G.IsNonBacktrackingWalk v) :=
  decidable_of_iff
    ((∀ i : Fin m, G.Adj (v i.castSucc) (v i.succ)) ∧
      (∀ i : Fin (m - 1), v ⟨i.val, by omega⟩ ≠ v ⟨i.val + 2, by omega⟩))
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.adj, h.noBacktrack⟩⟩

/-- A *simple path* of length `m` in `G` is a walk `v : Fin (m + 1) → V` whose vertices are
pairwise distinct. -/
structure IsSimplePath (G : SimpleGraph V) {m : ℕ} (v : Fin (m + 1) → V) : Prop where
  /-- Every consecutive pair of vertices is joined by an edge of `G`. -/
  adj : ∀ i : Fin m, G.Adj (v i.castSucc) (v i.succ)
  /-- All visited vertices are distinct. -/
  injective : Function.Injective v

instance instDecidableIsSimplePath (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {m : ℕ} (v : Fin (m + 1) → V) : Decidable (G.IsSimplePath v) :=
  decidable_of_iff
    ((∀ i : Fin m, G.Adj (v i.castSucc) (v i.succ)) ∧
      (∀ i j : Fin (m + 1), v i = v j → i = j))
    ⟨fun h => ⟨h.1, fun i j hij => h.2 i j hij⟩, fun h => ⟨h.adj, fun _ _ hij => h.injective hij⟩⟩

/-- Every simple (vertex-injective) path is a non-backtracking walk. -/
theorem IsSimplePath.isNonBacktrackingWalk {G : SimpleGraph V} {m : ℕ} {v : Fin (m + 1) → V}
    (h : G.IsSimplePath v) : G.IsNonBacktrackingWalk v where
  adj := h.adj
  noBacktrack i heq := by
    have hfin := h.injective heq
    have hval : i.val = i.val + 2 := congrArg Fin.val hfin
    omega

/-- The prefix of length `m` of a non-backtracking walk of length `m + 1` is non-backtracking. -/
theorem IsNonBacktrackingWalk.prefix {G : SimpleGraph V} {m : ℕ} {w : Fin (m + 2) → V}
    (hw : G.IsNonBacktrackingWalk w) :
    G.IsNonBacktrackingWalk (fun i : Fin (m + 1) => w i.castSucc) where
  adj i := by
    rw [← Fin.succ_castSucc]
    exact hw.adj i.castSucc
  noBacktrack i := hw.noBacktrack ⟨i.val, by omega⟩

/-- The finset of `Sym2 V` edges traversed by a vertex sequence `v : Fin (m + 1) → V`. -/
def walkSym2Edges [DecidableEq V] {m : ℕ} (v : Fin (m + 1) → V) : Finset (Sym2 V) :=
  Finset.univ.image fun i : Fin m => s(v i.castSucc, v i.succ)

/-- The finset of edges in `G.edgeSet` traversed by a vertex sequence `v : Fin (m + 1) → V`. -/
def walkEdgeFinset (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj] {m : ℕ}
    (v : Fin (m + 1) → V) : Finset G.edgeSet :=
  (walkSym2Edges v).subtype (· ∈ G.edgeSet)

/-- A simple path of length `m` traverses exactly `m` distinct edges in `Sym2 V`. -/
theorem card_walkSym2Edges_eq_of_isSimplePath [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {v : Fin (m + 1) → V} (h : G.IsSimplePath v) :
    (walkSym2Edges v).card = m := by
  unfold walkSym2Edges
  rw [card_image_of_injective]
  · simp
  · intro i j hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hi := congrArg Fin.val (h.injective h1)
      exact Fin.ext hi
    · have hi1 := congrArg Fin.val (h.injective h1)
      have hi2 := congrArg Fin.val (h.injective h2)
      simp only [Fin.val_castSucc, Fin.val_succ] at hi1 hi2
      omega

/-- A simple path of length `m` in `G` traverses exactly `m` distinct edges in `G.edgeSet`. -/
theorem card_walkEdgeFinset_eq_of_isSimplePath {G : SimpleGraph V} [DecidableEq V]
    [DecidableRel G.Adj] {m : ℕ} {v : Fin (m + 1) → V} (h : G.IsSimplePath v) :
    (G.walkEdgeFinset v).card = m := by
  unfold walkEdgeFinset
  rw [card_subtype, filter_true_of_mem]
  · exact card_walkSym2Edges_eq_of_isSimplePath h
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    exact h.adj i

/-- Non-backtracking walks of length `m ≥ 1` starting with a fixed directed edge `(u₀, u₁)`. -/
def nonBacktrackingWalksFromEdge (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u₀ u₁ : V) (m : ℕ) (hm : 1 ≤ m) : Finset (Fin (m + 1) → V) :=
  Finset.univ.filter fun w =>
    G.IsNonBacktrackingWalk w ∧ w ⟨0, by omega⟩ = u₀ ∧ w ⟨1, by omega⟩ = u₁

/-- Non-backtracking walks of length `m ≥ 1` starting at a fixed vertex `u₀`. -/
def nonBacktrackingWalksFromVertex (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u₀ : V) (m : ℕ) (hm : 1 ≤ m) : Finset (Fin (m + 1) → V) :=
  Finset.univ.filter fun w =>
    G.IsNonBacktrackingWalk w ∧ w ⟨0, by omega⟩ = u₀

/-- Non-backtracking walks of length `m ≥ 1` whose first directed edge `(w 0, w 1)` lies in `E₀`. -/
def nonBacktrackingWalksFromEdges (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (E₀ : Finset (V × V)) (m : ℕ) (hm : 1 ≤ m) :
    Finset (Fin (m + 1) → V) :=
  Finset.univ.filter fun w =>
    G.IsNonBacktrackingWalk w ∧ (w ⟨0, by omega⟩, w ⟨1, by omega⟩) ∈ E₀

/-- Simple paths of length `m ≥ 1` whose first directed edge `(w 0, w 1)` lies in `E₀`. -/
def simplePathsFromEdges (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (E₀ : Finset (V × V)) (m : ℕ) (hm : 1 ≤ m) : Finset (Fin (m + 1) → V) :=
  Finset.univ.filter fun w =>
    G.IsSimplePath w ∧ (w ⟨0, by omega⟩, w ⟨1, by omega⟩) ∈ E₀

private lemma card_nonBacktrackingWalksFromEdge_succ_le (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ u : V, (G.neighborFinset u).card ≤ Δ)
    (u₀ u₁ : V) :
    ∀ k : ℕ, (G.nonBacktrackingWalksFromEdge u₀ u₁ (k + 1) (Nat.succ_pos k)).card ≤ (Δ - 1) ^ k
  | 0 => by
    rw [pow_zero]
    let w₀ : Fin 2 → V := fun i => if i.val = 0 then u₀ else u₁
    have hsub : G.nonBacktrackingWalksFromEdge u₀ u₁ 1 (Nat.succ_pos 0) ⊆ {w₀} := by
      intro w hw
      rw [mem_singleton]
      obtain ⟨_, _, hw0, hw1⟩ := mem_filter.mp hw
      funext i
      fin_cases i
      · simpa [w₀] using hw0
      · simpa [w₀] using hw1
    exact (card_le_card hsub).trans (by simp)
  | k + 1 => by
    have ih := card_nonBacktrackingWalksFromEdge_succ_le G hdeg u₀ u₁ k
    let S := G.nonBacktrackingWalksFromEdge u₀ u₁ (k + 2) (Nat.succ_pos (k + 1))
    let P := G.nonBacktrackingWalksFromEdge u₀ u₁ (k + 1) (Nat.succ_pos k)
    let T : Finset (Σ _ : Fin (k + 2) → V, V) :=
      P.sigma fun w' =>
        (G.neighborFinset (w' (Fin.last (k + 1)))).erase (w' ⟨k, by omega⟩)
    let f : (Fin (k + 3) → V) → (Σ _ : Fin (k + 2) → V, V) :=
      fun w => ⟨fun i => w i.castSucc, w (Fin.last (k + 2))⟩
    have hf_maps : ∀ w ∈ S, f w ∈ T := by
      intro w hw
      obtain ⟨_, hnb, hw0, hw1⟩ := mem_filter.mp hw
      rw [mem_sigma]
      refine ⟨?_, ?_⟩
      · exact mem_filter.mpr ⟨mem_univ _, hnb.prefix, hw0, hw1⟩
      · rw [mem_erase, mem_neighborFinset]
        refine ⟨?_, ?_⟩
        · have hbt := hnb.noBacktrack ⟨k, by omega⟩
          intro heq
          exact hbt heq.symm
        · have hadj := hnb.adj (Fin.last (k + 1))
          simpa using hadj
    have hf_inj : Set.InjOn f S := by
      intro w₁ _ w₂ _ h
      simp only [f, Sigma.mk.inj_iff, heq_eq_eq] at h
      funext i
      refine Fin.lastCases ?_ ?_ i
      · exact h.2
      · intro j
        exact congrFun h.1 j
    have hcard_le : S.card ≤ T.card := card_le_card_of_injOn f hf_maps hf_inj
    have hT_le : T.card ≤ P.card * (Δ - 1) := by
      rw [card_sigma]
      calc ∑ w' ∈ P, ((G.neighborFinset (w' (Fin.last (k + 1)))).erase (w' ⟨k, by omega⟩)).card
          ≤ ∑ _w' ∈ P, (Δ - 1) := by
            refine sum_le_sum fun w' hw' => ?_
            have hnb' := (mem_filter.mp hw').2.1
            have hadj' : G.Adj (w' (Fin.last (k + 1))) (w' ⟨k, by omega⟩) := by
              have hstep := hnb'.adj (Fin.last k)
              exact (G.adj_comm _ _).mp (by simpa [Fin.last] using hstep)
            rw [card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj')]
            exact Nat.sub_le_sub_right (hdeg _) 1
        _ = P.card * (Δ - 1) := by rw [sum_const, smul_eq_mul]
    calc S.card ≤ T.card := hcard_le
      _ ≤ P.card * (Δ - 1) := hT_le
      _ ≤ (Δ - 1) ^ k * (Δ - 1) := Nat.mul_le_mul_right (Δ - 1) ih
      _ = (Δ - 1) ^ (k + 1) := (pow_succ (Δ - 1) k).symm

/-- In a graph of maximum degree at most `Δ`, there are at most `(Δ - 1) ^ (m - 1)`
non-backtracking walks of length `m ≥ 1` starting with a fixed directed edge `(u₀, u₁)`. -/
theorem card_nonBacktrackingWalk_fromEdge_le (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ u : V, (G.neighborFinset u).card ≤ Δ) (u₀ u₁ : V)
    {m : ℕ} (hm : 1 ≤ m) :
    (G.nonBacktrackingWalksFromEdge u₀ u₁ m hm).card ≤ (Δ - 1) ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa using card_nonBacktrackingWalksFromEdge_succ_le G hdeg u₀ u₁ k

/-- In a graph of maximum degree at most `Δ`, there are at most `Δ * (Δ - 1) ^ (m - 1)`
non-backtracking walks of length `m ≥ 1` starting at a fixed vertex `u₀`. -/
theorem card_nonBacktrackingWalk_fromVertex_le (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ u : V, (G.neighborFinset u).card ≤ Δ) (u₀ : V)
    {m : ℕ} (hm : 1 ≤ m) :
    (G.nonBacktrackingWalksFromVertex u₀ m hm).card ≤ Δ * (Δ - 1) ^ (m - 1) := by
  have hsub :
      G.nonBacktrackingWalksFromVertex u₀ m hm ⊆
        (G.neighborFinset u₀).biUnion fun u₁ =>
          G.nonBacktrackingWalksFromEdge u₀ u₁ m hm := by
    intro w hw
    obtain ⟨_, hnb, hw0⟩ := mem_filter.mp hw
    refine mem_biUnion.mpr ⟨w ⟨1, by omega⟩, ?_, ?_⟩
    · rw [mem_neighborFinset, ← hw0]
      exact hnb.adj ⟨0, by omega⟩
    · exact mem_filter.mpr ⟨mem_univ _, hnb, hw0, rfl⟩
  calc (G.nonBacktrackingWalksFromVertex u₀ m hm).card
      ≤ ((G.neighborFinset u₀).biUnion fun u₁ =>
          G.nonBacktrackingWalksFromEdge u₀ u₁ m hm).card := card_le_card hsub
    _ ≤ ∑ u₁ ∈ G.neighborFinset u₀, (G.nonBacktrackingWalksFromEdge u₀ u₁ m hm).card :=
        card_biUnion_le
    _ ≤ ∑ _u₁ ∈ G.neighborFinset u₀, (Δ - 1) ^ (m - 1) :=
        sum_le_sum fun u₁ _ => card_nonBacktrackingWalk_fromEdge_le G hdeg u₀ u₁ hm
    _ = (G.neighborFinset u₀).card * (Δ - 1) ^ (m - 1) := by rw [sum_const, smul_eq_mul]
    _ ≤ Δ * (Δ - 1) ^ (m - 1) := Nat.mul_le_mul_right _ (hdeg u₀)

/-- In a graph of maximum degree at most `Δ`, there are at most `E₀.card * (Δ - 1) ^ (m - 1)`
non-backtracking walks of length `m ≥ 1` whose initial directed edge lies in `E₀`. -/
theorem card_nonBacktrackingWalk_fromEdges_le (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {Δ : ℕ} (hdeg : ∀ u : V, (G.neighborFinset u).card ≤ Δ)
    (E₀ : Finset (V × V)) {m : ℕ} (hm : 1 ≤ m) :
    (G.nonBacktrackingWalksFromEdges E₀ m hm).card ≤ E₀.card * (Δ - 1) ^ (m - 1) := by
  have hsub :
      G.nonBacktrackingWalksFromEdges E₀ m hm ⊆
        E₀.biUnion fun e => G.nonBacktrackingWalksFromEdge e.1 e.2 m hm := by
    intro w hw
    obtain ⟨_, hnb, he⟩ := mem_filter.mp hw
    exact mem_biUnion.mpr ⟨(w ⟨0, by omega⟩, w ⟨1, by omega⟩), he,
      mem_filter.mpr ⟨mem_univ _, hnb, rfl, rfl⟩⟩
  calc (G.nonBacktrackingWalksFromEdges E₀ m hm).card
      ≤ (E₀.biUnion fun e => G.nonBacktrackingWalksFromEdge e.1 e.2 m hm).card :=
        card_le_card hsub
    _ ≤ ∑ e ∈ E₀, (G.nonBacktrackingWalksFromEdge e.1 e.2 m hm).card := card_biUnion_le
    _ ≤ ∑ _e ∈ E₀, (Δ - 1) ^ (m - 1) :=
        sum_le_sum fun e _ => card_nonBacktrackingWalk_fromEdge_le G hdeg e.1 e.2 hm
    _ = E₀.card * (Δ - 1) ^ (m - 1) := by rw [sum_const, smul_eq_mul]

/-- In a graph of maximum degree at most `Δ`, starting from a set `E₀` of at most `B` directed
initial edges, there are at most `B * (Δ - 1) ^ (m - 1)` non-backtracking walks of length
`m ≥ 1` (Fowler `1206.0800v2`, p. 2: `B = 3 n²`, `Δ = 12` yields `3 n² * 11 ^ (m - 1)`). -/
theorem card_nonBacktrackingWalk_le (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {Δ B : ℕ} (hdeg : ∀ u : V, (G.neighborFinset u).card ≤ Δ)
    {E₀ : Finset (V × V)} (hE₀ : E₀.card ≤ B) {m : ℕ} (hm : 1 ≤ m) :
    (G.nonBacktrackingWalksFromEdges E₀ m hm).card ≤ B * (Δ - 1) ^ (m - 1) :=
  (card_nonBacktrackingWalk_fromEdges_le G hdeg E₀ hm).trans (Nat.mul_le_mul_right _ hE₀)

/-- Simple paths of length `m ≥ 1` starting at a set `E₀` of at most `B` directed boundary edges
number at most `B * (Δ - 1) ^ (m - 1)`. -/
theorem card_simplePath_fromEdges_le (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {Δ B : ℕ} (hdeg : ∀ u : V, (G.neighborFinset u).card ≤ Δ)
    {E₀ : Finset (V × V)} (hE₀ : E₀.card ≤ B) {m : ℕ} (hm : 1 ≤ m) :
    (G.simplePathsFromEdges E₀ m hm).card ≤ B * (Δ - 1) ^ (m - 1) := by
  have hsub : G.simplePathsFromEdges E₀ m hm ⊆ G.nonBacktrackingWalksFromEdges E₀ m hm := by
    intro w hw
    obtain ⟨_, hsp, he⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_univ _, hsp.isNonBacktrackingWalk, he⟩
  exact (card_le_card hsub).trans (card_nonBacktrackingWalk_le G hdeg hE₀ hm)

/-- Any family `ℱ` of edge sets whose members of cardinality `m ≥ 1` are realized as edge sets of
non-backtracking walks of length `m` starting in `E₀` (`E₀.card ≤ B`) has at most
`B * (Δ - 1) ^ (m - 1)` members of cardinality `m`. -/
theorem card_edgeFamily_of_nonBacktracking_le (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {Δ B : ℕ} (hdeg : ∀ u : V, (G.neighborFinset u).card ≤ Δ)
    {E₀ : Finset (V × V)} (hE₀ : E₀.card ≤ B)
    (ℱ : Finset (Finset G.edgeSet)) {m : ℕ} (hm : 1 ≤ m)
    (hreal : ∀ P ∈ ℱ, P.card = m →
      ∃ w ∈ G.nonBacktrackingWalksFromEdges E₀ m hm, G.walkEdgeFinset w = P) :
    (ℱ.filter fun P => P.card = m).card ≤ B * (Δ - 1) ^ (m - 1) := by
  have hsub :
      ℱ.filter (fun P => P.card = m) ⊆
        (G.nonBacktrackingWalksFromEdges E₀ m hm).image (G.walkEdgeFinset) := by
    intro P hP
    obtain ⟨hPmem, hPcard⟩ := mem_filter.mp hP
    obtain ⟨w, hw, rfl⟩ := hreal P hPmem hPcard
    exact mem_image_of_mem _ hw
  calc (ℱ.filter fun P => P.card = m).card
      ≤ ((G.nonBacktrackingWalksFromEdges E₀ m hm).image (G.walkEdgeFinset)).card :=
        card_le_card hsub
    _ ≤ (G.nonBacktrackingWalksFromEdges E₀ m hm).card := card_image_le
    _ ≤ B * (Δ - 1) ^ (m - 1) := card_nonBacktrackingWalk_le G hdeg hE₀ hm

end NonBacktracking

end SimpleGraph

/-! ### Fowler's matching failure probability bound, threshold constant, and 3D matching graph -/

namespace Fowler

/-! #### General and surface-code matching failure probability bounds -/

/-- General matching-decoder logical failure probability bound under local stochastic edge noise
at rate `ε`: if a family `ℱ` of logical error paths of length at least `d ≥ 1` has at most
`B * (Δ - 1) ^ (m - 1)` paths of length `m ≥ d` (with `Δ ≥ 2`) and `2 * (Δ - 1) * √ε < 1`, then
the probability that some path in `ℱ` is at least half faulty is at most
`(B / (Δ - 1)) * (2 * (Δ - 1) * √ε) ^ d / (1 - 2 * (Δ - 1) * √ε)`. -/
theorem prob_logicalFail_le_general {E : Type*} [Fintype E] [DecidableEq E]
    {w : Finset E → ℝ} {ε B : ℝ} {d Δ : ℕ}
    (h : IsLocalStochastic w (fun _ => ε))
    (ℱ : Finset (Finset E))
    (hd1 : 1 ≤ d) (hΔ : 2 ≤ Δ) (hB : 0 ≤ B)
    (hε0 : 0 ≤ ε) (hr : 2 * ((Δ : ℝ) - 1) * Real.sqrt ε < 1)
    (hcount : ∀ m, d ≤ m →
      (#(ℱ.filter fun P => P.card = m) : ℝ) ≤ B * ((Δ : ℝ) - 1) ^ (m - 1))
    (hd : ∀ P ∈ ℱ, d ≤ P.card) :
    ∑ Φ with ∃ P ∈ ℱ, P.card ≤ 2 * (P ∩ Φ).card, w Φ ≤
      (B / ((Δ : ℝ) - 1)) * (2 * ((Δ : ℝ) - 1) * Real.sqrt ε) ^ d /
        (1 - 2 * ((Δ : ℝ) - 1) * Real.sqrt ε) := by
  have hΔ_ge1 : (1 : ℝ) ≤ (Δ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) - 1 := by linarith
  have hε1 : ε ≤ 1 := by
    have hsqrt_le : Real.sqrt ε ≤ 1 := by
      have h1 : 2 * Real.sqrt ε ≤ 2 * ((Δ : ℝ) - 1) * Real.sqrt ε := by
        nlinarith [Real.sqrt_nonneg ε]
      linarith
    have hsq : (Real.sqrt ε) ^ 2 ≤ 1 ^ 2 := by
      nlinarith [Real.sqrt_nonneg ε]
    rwa [Real.sq_sqrt hε0, one_pow] at hsq
  have hA : 0 ≤ B / ((Δ : ℝ) - 1) := div_nonneg hB hΔ_pos.le
  have hcount' : ∀ m, d ≤ m →
      (#(ℱ.filter fun P => P.card = m) : ℝ) ≤ (B / ((Δ : ℝ) - 1)) * ((Δ : ℝ) - 1) ^ m := by
    intro m hm
    have hm1 : 1 ≤ m := hd1.trans hm
    have heq : (B / ((Δ : ℝ) - 1)) * ((Δ : ℝ) - 1) ^ m = B * ((Δ : ℝ) - 1) ^ (m - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      rw [Nat.add_sub_cancel, pow_succ']
      field_simp [hΔ_pos.ne']
    rw [heq]
    exact hcount m hm
  exact BadFamily.prob_exists_halfFaulty_le h ℱ hε1 hA hΔ_pos.le hr hcount' hd

/-- For `0 ≤ ε`, the convergence condition `22 * √ε < 1` is equivalent to `ε < 1 / 484`. -/
theorem twentyTwo_mul_sqrt_lt_one_iff {ε : ℝ} (hε0 : 0 ≤ ε) :
    22 * Real.sqrt ε < 1 ↔ ε < 1 / 484 := by
  have hsq : (22 * Real.sqrt ε) ^ 2 = 484 * ε := by
    rw [mul_pow, Real.sq_sqrt hε0]
    norm_num
  have hnn : 0 ≤ 22 * Real.sqrt ε := by positivity
  constructor
  · intro h
    have hlt : (22 * Real.sqrt ε) ^ 2 < 1 ^ 2 := by nlinarith
    rw [hsq] at hlt
    linarith
  · intro h
    have hlt : (22 * Real.sqrt ε) ^ 2 < 1 ^ 2 := by rw [hsq]; linarith
    nlinarith

/-- Fowler's surface-code matching failure probability bound (`1206.0800v2`, eq. `expsup`):
specializing `prob_logicalFail_le_general` to `B = 3 n²`, `Δ = 12`, and `d = n + 1`, whenever
`0 ≤ ε < 1 / 484` we obtain
`P_fail ≤ ((3 * n²) / 11) * (22 * √ε) ^ (n + 1) / (1 - 22 * √ε)`. -/
theorem prob_logicalFail_le_surface {E : Type*} [Fintype E] [DecidableEq E]
    {w : Finset E → ℝ} {ε : ℝ} {n : ℕ}
    (h : IsLocalStochastic w (fun _ => ε))
    (ℱ : Finset (Finset E))
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 484)
    (hcount : ∀ m, n + 1 ≤ m →
      (#(ℱ.filter fun P => P.card = m) : ℝ) ≤ 3 * (n : ℝ) ^ 2 * 11 ^ (m - 1))
    (hd : ∀ P ∈ ℱ, n + 1 ≤ P.card) :
    ∑ Φ with ∃ P ∈ ℱ, P.card ≤ 2 * (P ∩ Φ).card, w Φ ≤
      ((3 * (n : ℝ) ^ 2) / 11) * (22 * Real.sqrt ε) ^ (n + 1) / (1 - 22 * Real.sqrt ε) := by
  have hr22 : 22 * Real.sqrt ε < 1 := (twentyTwo_mul_sqrt_lt_one_iff hε0).mpr hε
  have hr : 2 * ((12 : ℕ) - 1 : ℝ) * Real.sqrt ε < 1 := by
    have : 2 * ((12 : ℕ) - 1 : ℝ) * Real.sqrt ε = 22 * Real.sqrt ε := by norm_num
    linarith
  have hres := prob_logicalFail_le_general (B := 3 * (n : ℝ) ^ 2) (d := n + 1) (Δ := 12)
    h ℱ (Nat.succ_pos n) (by norm_num) (by positivity) hε0 hr
    (by
      intro m hm
      have h11 : ((12 : ℕ) : ℝ) - 1 = 11 := by norm_num
      rw [h11]
      exact hcount m hm)
    hd
  refine hres.trans_eq ?_
  norm_num

/-! #### Explicit rational threshold `5 / 6776` and exponential suppression -/

/-- Under Fowler's named circuit-level edge-rate hypothesis `ε ≤ 14 * p / 5`, any physical error
rate `p < 5 / 6776` guarantees `ε < 1 / 484`. -/
theorem edgeRate_lt_inv_484_of_le_mul {ε p : ℝ} (hε : ε ≤ 14 * p / 5) (hp : p < 5 / 6776) :
    ε < 1 / 484 := by
  linarith

/-- Under the strict circuit-level edge-rate hypothesis `ε < 14 * p / 5`, even `p ≤ 5 / 6776`
guarantees `ε < 1 / 484`. -/
theorem edgeRate_lt_inv_484_of_lt_mul {ε p : ℝ} (hε : ε < 14 * p / 5) (hp : p ≤ 5 / 6776) :
    ε < 1 / 484 := by
  linarith

/-- Decimal bracketing of the exact rational threshold `5 / 6776 ≈ 7.37898 × 10⁻⁴`:
`7.37 × 10⁻⁴ < 5 / 6776 < 7.4 × 10⁻⁴`. Note that Fowler (`1206.0800v2`) rounds `7.379 × 10⁻⁴`
up to two significant digits (`7.4 × 10⁻⁴`), which slightly exceeds `5 / 6776`. -/
theorem exact_threshold_bounds :
    (737 : ℝ) / 1000000 < 5 / 6776 ∧ (5 : ℝ) / 6776 < 74 / 100000 := by
  constructor <;> norm_num

/-- Four-significant-digit decimal bracketing of the exact rational threshold `5 / 6776`:
`7.378 × 10⁻⁴ < 5 / 6776 < 7.379 × 10⁻⁴`. -/
theorem exact_threshold_tight_bounds :
    (7378 : ℝ) / 10000000 < 5 / 6776 ∧ (5 : ℝ) / 6776 < 7379 / 10000000 := by
  constructor <;> norm_num

/-- Machine-checked verification of the rounding gap in Fowler (`1206.0800v2`): at the rounded
value `p = 7.4 × 10⁻⁴`, the edge-rate upper bound `14 * p / 5 = 0.002072` strictly exceeds
`1 / 484 ≈ 0.0020661`. -/
theorem rounded_74e_neg4_exceeds_threshold :
    (1 : ℝ) / 484 < 14 * (74 / 100000 : ℝ) / 5 := by
  norm_num

/-- Exact rational threshold theorem for Fowler's surface-code matching bound: under
`ε ≤ 14 * p / 5` and `p < 5 / 6776`, the decay parameter satisfies `22 * √ε < 1` and the logical
failure probability satisfies Fowler's eq. `expsup`. -/
theorem threshold_exact {E : Type*} [Fintype E] [DecidableEq E]
    {w : Finset E → ℝ} {ε p : ℝ} {n : ℕ}
    (h : IsLocalStochastic w (fun _ => ε))
    (ℱ : Finset (Finset E))
    (hε0 : 0 ≤ ε) (hεp : ε ≤ 14 * p / 5) (hp : p < 5 / 6776)
    (hcount : ∀ m, n + 1 ≤ m →
      (#(ℱ.filter fun P => P.card = m) : ℝ) ≤ 3 * (n : ℝ) ^ 2 * 11 ^ (m - 1))
    (hd : ∀ P ∈ ℱ, n + 1 ≤ P.card) :
    22 * Real.sqrt ε < 1 ∧
      ∑ Φ with ∃ P ∈ ℱ, P.card ≤ 2 * (P ∩ Φ).card, w Φ ≤
        ((3 * (n : ℝ) ^ 2) / 11) * (22 * Real.sqrt ε) ^ (n + 1) / (1 - 22 * Real.sqrt ε) := by
  have hε : ε < 1 / 484 := edgeRate_lt_inv_484_of_le_mul hεp hp
  exact ⟨(twentyTwo_mul_sqrt_lt_one_iff hε0).mpr hε,
    prob_logicalFail_le_surface h ℱ hε0 hε hcount hd⟩

/-- Certified decimal threshold theorem (`p ≤ 7.37 × 10⁻⁴ < 5 / 6776`): under `ε ≤ 14 * p / 5`,
every physical error rate `p ≤ 737 / 1000000` implies `ε < 1 / 484`, `22 * √ε < 1`, and
Fowler's eq. `expsup` logical failure probability bound. -/
theorem threshold_737e_neg6 {E : Type*} [Fintype E] [DecidableEq E]
    {w : Finset E → ℝ} {ε p : ℝ} {n : ℕ}
    (h : IsLocalStochastic w (fun _ => ε))
    (ℱ : Finset (Finset E))
    (hε0 : 0 ≤ ε) (hεp : ε ≤ 14 * p / 5) (hp : p ≤ 737 / 1000000)
    (hcount : ∀ m, n + 1 ≤ m →
      (#(ℱ.filter fun P => P.card = m) : ℝ) ≤ 3 * (n : ℝ) ^ 2 * 11 ^ (m - 1))
    (hd : ∀ P ∈ ℱ, n + 1 ≤ P.card) :
    ε < 1 / 484 ∧ 22 * Real.sqrt ε < 1 ∧
      ∑ Φ with ∃ P ∈ ℱ, P.card ≤ 2 * (P ∩ Φ).card, w Φ ≤
        ((3 * (n : ℝ) ^ 2) / 11) * (22 * Real.sqrt ε) ^ (n + 1) / (1 - 22 * Real.sqrt ε) := by
  have hp' : p < 5 / 6776 := lt_of_le_of_lt hp exact_threshold_bounds.1
  have hres := threshold_exact h ℱ hε0 hεp hp' hcount hd
  exact ⟨edgeRate_lt_inv_484_of_le_mul hεp hp', hres.1, hres.2⟩

/-- Exponential suppression as `n → ∞`: whenever `0 ≤ ε < 1 / 484`, Fowler's eq. `expsup`
upper bound `((3 * n²) / 11) * (22 * √ε) ^ (n + 1) / (1 - 22 * √ε)` tends to `0` as `n → ∞`. -/
theorem tendsto_zero_surface {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 484) :
    Filter.Tendsto
      (fun n : ℕ =>
        ((3 * (n : ℝ) ^ 2) / 11) * (22 * Real.sqrt ε) ^ (n + 1) / (1 - 22 * Real.sqrt ε))
      Filter.atTop (nhds 0) := by
  set r : ℝ := 22 * Real.sqrt ε
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (twentyTwo_mul_sqrt_lt_one_iff hε0).mpr hε
  have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  have hpow : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 2 hr0 hr1
  have hconst := hpow.const_mul (3 * r / (11 * (1 - r)))
  rw [mul_zero] at hconst
  refine hconst.congr fun n => ?_
  field_simp [h1r]
  rw [pow_succ]
  ring

/-- Exponential suppression under Fowler's named circuit-level edge-rate hypothesis
`ε ≤ 14 * p / 5` and `p < 5 / 6776`. -/
theorem tendsto_zero_of_lt_exactThreshold {ε p : ℝ} (hε0 : 0 ≤ ε)
    (hεp : ε ≤ 14 * p / 5) (hp : p < 5 / 6776) :
    Filter.Tendsto
      (fun n : ℕ =>
        ((3 * (n : ℝ) ^ 2) / 11) * (22 * Real.sqrt ε) ^ (n + 1) / (1 - 22 * Real.sqrt ε))
      Filter.atTop (nhds 0) :=
  tendsto_zero_surface hε0 (edgeRate_lt_inv_484_of_le_mul hεp hp)

/-! #### Constructive 3D surface-code matching graph -/

/-- The 12 displacement vectors of Fowler's 3D space-time surface-code matching graph:
4 spatial (`±x`, `±y`), 2 temporal (`±t`), and 6 space-time diagonal hook edges
(`(±1, 0, ±1)`, `(0, ±1, ±1)`, `(±1, ±1, ±1)`). -/
def fowlerOffsets : Finset (ℤ × ℤ × ℤ) :=
  { (1, 0, 0), (-1, 0, 0),
    (0, 1, 0), (0, -1, 0),
    (0, 0, 1), (0, 0, -1),
    (1, 0, 1), (-1, 0, -1),
    (0, 1, 1), (0, -1, -1),
    (1, 1, 1), (-1, -1, -1) }

/-- `fowlerOffsets` contains exactly `12` distinct space-time displacement vectors. -/
theorem card_fowlerOffsets : fowlerOffsets.card = 12 := by
  decide

/-- The zero displacement `(0, 0, 0)` is not in `fowlerOffsets` (giving looplessness). -/
theorem zero_notMem_fowlerOffsets : ((0 : ℤ), (0 : ℤ), (0 : ℤ)) ∉ fowlerOffsets := by
  decide

/-- `fowlerOffsets` is closed under negation (giving symmetry of adjacency). -/
theorem neg_mem_fowlerOffsets {o : ℤ × ℤ × ℤ} (ho : o ∈ fowlerOffsets) :
    (-o.1, -o.2.1, -o.2.2) ∈ fowlerOffsets := by
  have h : ∀ x ∈ fowlerOffsets, (-x.1, -x.2.1, -x.2.2) ∈ fowlerOffsets := by decide
  exact h o ho

/-- Every offset in `fowlerOffsets` changes each space-time coordinate by at most `1`. -/
theorem fowlerOffsets_abs_le_one {o : ℤ × ℤ × ℤ} (ho : o ∈ fowlerOffsets) :
    |o.1| ≤ 1 ∧ |o.2.1| ≤ 1 ∧ |o.2.2| ≤ 1 := by
  have h : ∀ x ∈ fowlerOffsets, |x.1| ≤ 1 ∧ |x.2.1| ≤ 1 ∧ |x.2.2| ≤ 1 := by decide
  exact h o ho

/-- Exactly `3` offsets in `fowlerOffsets` step forward in the `x`-direction (`dx = +1`). -/
theorem card_fowlerOffsets_posX : (fowlerOffsets.filter fun o => o.1 = 1).card = 3 := by
  decide

/-- Signed integer displacement from vertex `u` to vertex `v` in `Fin L × Fin L × Fin T`. -/
def vertexDisp {L T : ℕ} (u v : Fin L × Fin L × Fin T) : ℤ × ℤ × ℤ :=
  ((v.1 : ℤ) - (u.1 : ℤ), (v.2.1 : ℤ) - (u.2.1 : ℤ), (v.2.2 : ℤ) - (u.2.2 : ℤ))

/-- For any fixed base vertex `u`, the displacement map `v ↦ vertexDisp u v` is injective. -/
theorem vertexDisp_injective {L T : ℕ} (u : Fin L × Fin L × Fin T) :
    Function.Injective (vertexDisp u) := by
  rintro ⟨x₁, y₁, t₁⟩ ⟨x₂, y₂, t₂⟩ h
  simp only [vertexDisp, Prod.mk.injEq, sub_left_inj, Nat.cast_inj, Fin.val_inj] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

/-- Fowler's constructive 3D space-time surface-code matching graph on `Fin L × Fin L × Fin T`:
two vertices are adjacent iff their integer displacement lies in `fowlerOffsets` (4 spatial,
2 temporal, and 6 diagonal hook edges). -/
def surfaceMatchingGraph (L T : ℕ) : SimpleGraph (Fin L × Fin L × Fin T) where
  Adj u v := vertexDisp u v ∈ fowlerOffsets
  symm := ⟨fun u v h => by
    have hneg := neg_mem_fowlerOffsets h
    have heq : vertexDisp v u =
        (-(vertexDisp u v).1, -(vertexDisp u v).2.1, -(vertexDisp u v).2.2) := by
      simp [vertexDisp]
    rwa [heq]⟩
  loopless := ⟨fun u h => by
    have hzero : vertexDisp u u = (0, 0, 0) := by simp [vertexDisp]
    rw [hzero] at h
    exact zero_notMem_fowlerOffsets h⟩

instance instDecidableRelSurfaceMatchingGraph (L T : ℕ) :
    DecidableRel (surfaceMatchingGraph L T).Adj :=
  fun u v => inferInstanceAs (Decidable (vertexDisp u v ∈ fowlerOffsets))

/-- Every vertex in Fowler's 3D space-time surface-code matching graph has degree at most `12`. -/
theorem degree_surfaceMatchingGraph_le_twelve (L T : ℕ) (u : Fin L × Fin L × Fin T) :
    ((surfaceMatchingGraph L T).neighborFinset u).card ≤ 12 := by
  rw [← card_fowlerOffsets]
  refine card_le_card_of_injOn (vertexDisp u) ?_ (vertexDisp_injective u).injOn
  intro v hv
  exact (SimpleGraph.mem_neighborFinset _ _ _).mp hv

/-- Every interior vertex of `surfaceMatchingGraph L T` has degree exactly `12`. -/
theorem degree_surfaceMatchingGraph_interior_eq_twelve {L T : ℕ} (u : Fin L × Fin L × Fin T)
    (hx0 : 0 < u.1.val) (hx1 : u.1.val + 1 < L)
    (hy0 : 0 < u.2.1.val) (hy1 : u.2.1.val + 1 < L)
    (ht0 : 0 < u.2.2.val) (ht1 : u.2.2.val + 1 < T) :
    ((surfaceMatchingGraph L T).neighborFinset u).card = 12 := by
  apply le_antisymm (degree_surfaceMatchingGraph_le_twelve L T u)
  rw [← card_fowlerOffsets]
  have himg :
      fowlerOffsets ⊆ ((surfaceMatchingGraph L T).neighborFinset u).image (vertexDisp u) := by
    intro o ho
    obtain ⟨hox, hoy, hot⟩ := fowlerOffsets_abs_le_one ho
    have hx_nn : 0 ≤ (u.1.val : ℤ) + o.1 := by
      have := (abs_le.mp hox).1
      omega
    have hx_lt : ((u.1.val : ℤ) + o.1).toNat < L := by
      have := (abs_le.mp hox).2
      omega
    have hy_nn : 0 ≤ (u.2.1.val : ℤ) + o.2.1 := by
      have := (abs_le.mp hoy).1
      omega
    have hy_lt : ((u.2.1.val : ℤ) + o.2.1).toNat < L := by
      have := (abs_le.mp hoy).2
      omega
    have ht_nn : 0 ≤ (u.2.2.val : ℤ) + o.2.2 := by
      have := (abs_le.mp hot).1
      omega
    have ht_lt : ((u.2.2.val : ℤ) + o.2.2).toNat < T := by
      have := (abs_le.mp hot).2
      omega
    let v : Fin L × Fin L × Fin T :=
      (⟨((u.1.val : ℤ) + o.1).toNat, hx_lt⟩,
        ⟨((u.2.1.val : ℤ) + o.2.1).toNat, hy_lt⟩,
        ⟨((u.2.2.val : ℤ) + o.2.2).toNat, ht_lt⟩)
    have hdisp : vertexDisp u v = o := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [vertexDisp, v] <;> omega
    refine mem_image.mpr ⟨v, ?_, hdisp⟩
    rw [SimpleGraph.mem_neighborFinset]
    change vertexDisp u v ∈ fowlerOffsets
    rwa [hdisp]
  calc fowlerOffsets.card
      ≤ (((surfaceMatchingGraph L T).neighborFinset u).image (vertexDisp u)).card :=
        card_le_card himg
    _ ≤ ((surfaceMatchingGraph L T).neighborFinset u).card := card_image_le

/-- The directed boundary-entering edges of `surfaceMatchingGraph L T`: directed edges `(u, v)`
stepping from the `x = 0` boundary face into the `x = 1` layer. -/
def surfaceBoundaryEdges (L T : ℕ) :
    Finset ((Fin L × Fin L × Fin T) × (Fin L × Fin L × Fin T)) :=
  Finset.univ.filter fun e =>
    (surfaceMatchingGraph L T).Adj e.1 e.2 ∧ e.1.1.val = 0 ∧ e.2.1.val = 1

/-- Each boundary vertex `(0, y, t)` has at most `3` edges stepping into `x = 1`
(corresponding to the 3 offsets `(1, 0, 0)`, `(1, 0, 1)`, `(1, 1, 1)`), so
`(surfaceBoundaryEdges L T).card ≤ 3 * L * T`. -/
theorem card_surfaceBoundaryEdges_le (L T : ℕ) :
    (surfaceBoundaryEdges L T).card ≤ 3 * L * T := by
  let target : Finset (Fin L × Fin T × (ℤ × ℤ × ℤ)) :=
    (Finset.univ : Finset (Fin L)) ×ˢ
      ((Finset.univ : Finset (Fin T)) ×ˢ (fowlerOffsets.filter fun o => o.1 = 1))
  let f : ((Fin L × Fin L × Fin T) × (Fin L × Fin L × Fin T)) →
      Fin L × Fin T × (ℤ × ℤ × ℤ) :=
    fun e => (e.1.2.1, e.1.2.2, vertexDisp e.1 e.2)
  have hf_maps : ∀ e ∈ surfaceBoundaryEdges L T, f e ∈ target := by
    intro e he
    obtain ⟨_, hadj, hx0, hx1⟩ := mem_filter.mp he
    refine mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨hadj, ?_⟩⟩⟩
    change (e.2.1.val : ℤ) - (e.1.1.val : ℤ) = 1
    rw [hx0, hx1]
    norm_num
  have hf_inj : Set.InjOn f (surfaceBoundaryEdges L T) := by
    intro e₁ he₁ e₂ he₂ h
    obtain ⟨_, _, hx₁0, _⟩ := mem_filter.mp he₁
    obtain ⟨_, _, hx₂0, _⟩ := mem_filter.mp he₂
    simp only [f, Prod.mk.injEq] at h
    have hu : e₁.1 = e₂.1 := by
      refine Prod.ext (Fin.ext (by omega)) (Prod.ext h.1 h.2.1)
    have hv : e₁.2 = e₂.2 := by
      rw [hu] at h
      exact vertexDisp_injective e₂.1 h.2.2
    exact Prod.ext hu hv
  calc (surfaceBoundaryEdges L T).card
      ≤ target.card := card_le_card_of_injOn f hf_maps hf_inj
    _ = L * (T * 3) := by
        simp [target, card_product, card_fowlerOffsets_posX]
    _ = 3 * L * T := by ring

/-- For an `n × n` space-time boundary, `surfaceBoundaryEdges n n` has at most `3 * n²` directed
edges. -/
theorem card_surfaceBoundaryEdges_square_le (n : ℕ) :
    (surfaceBoundaryEdges n n).card ≤ 3 * n ^ 2 := by
  have h := card_surfaceBoundaryEdges_le n n
  simpa [sq, mul_assoc] using h

/-- Every walk of length `m` in `surfaceMatchingGraph L T` changes the `x`-coordinate by at most
`m`. -/
theorem walk_x_diff_le_length {L T m : ℕ} (w : Fin (m + 1) → Fin L × Fin L × Fin T)
    (hadj : ∀ i : Fin m, (surfaceMatchingGraph L T).Adj (w i.castSucc) (w i.succ)) :
    |((w (Fin.last m)).1.val : ℤ) - ((w 0).1.val : ℤ)| ≤ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hpre :
        |((w (Fin.last k).castSucc).1.val : ℤ) - ((w (0 : Fin (k + 1)).castSucc).1.val : ℤ)| ≤
          (k : ℤ) :=
      ih (fun i => w i.castSucc) (fun i => by
        rw [← Fin.succ_castSucc]
        exact hadj i.castSucc)
    have hlast :
        |((w (Fin.last (k + 1))).1.val : ℤ) - ((w (Fin.last k).castSucc).1.val : ℤ)| ≤ 1 :=
      (fowlerOffsets_abs_le_one (hadj (Fin.last k))).1
    have htri :
        |((w (Fin.last (k + 1))).1.val : ℤ) - ((w (0 : Fin (k + 1)).castSucc).1.val : ℤ)| ≤
          |((w (Fin.last (k + 1))).1.val : ℤ) - ((w (Fin.last k).castSucc).1.val : ℤ)| +
            |((w (Fin.last k).castSucc).1.val : ℤ) -
              ((w (0 : Fin (k + 1)).castSucc).1.val : ℤ)| := by
      have hdecomp :
          ((w (Fin.last (k + 1))).1.val : ℤ) - ((w (0 : Fin (k + 1)).castSucc).1.val : ℤ) =
            (((w (Fin.last (k + 1))).1.val : ℤ) - ((w (Fin.last k).castSucc).1.val : ℤ)) +
              (((w (Fin.last k).castSucc).1.val : ℤ) -
                ((w (0 : Fin (k + 1)).castSucc).1.val : ℤ)) := by ring
      rw [hdecomp]
      exact abs_add_le _ _
    have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := rfl
    rw [h0]
    push_cast
    linarith

/-- Any walk in `surfaceMatchingGraph L T` from the `x = 0` face to the `x = L - 1` face has
length at least `L - 1`. -/
theorem length_ge_of_crossing {L T m : ℕ} (w : Fin (m + 1) → Fin L × Fin L × Fin T)
    (hadj : ∀ i : Fin m, (surfaceMatchingGraph L T).Adj (w i.castSucc) (w i.succ))
    (hstart : (w 0).1.val = 0) (hend : (w (Fin.last m)).1.val = L - 1) :
    L - 1 ≤ m := by
  have h := walk_x_diff_le_length w hadj
  rw [hstart, hend] at h
  have hle : ((L - 1 : ℕ) : ℤ) ≤ (m : ℤ) := by
    have := (abs_le.mp h).2
    omega
  exact_mod_cast hle

/-! #### End-to-end threshold theorems on `surfaceMatchingGraph` -/

/-- Non-backtracking walks of length `m ≥ 1` in `surfaceMatchingGraph L T` starting from at most
`B` directed edges number at most `B * 11 ^ (m - 1)`. -/
theorem card_nonBacktrackingWalk_surfaceMatchingGraph_le {L T B m : ℕ}
    {E₀ : Finset ((Fin L × Fin L × Fin T) × (Fin L × Fin L × Fin T))}
    (hE₀ : E₀.card ≤ B) (hm : 1 ≤ m) :
    ((surfaceMatchingGraph L T).nonBacktrackingWalksFromEdges E₀ m hm).card ≤
      B * 11 ^ (m - 1) :=
  SimpleGraph.card_nonBacktrackingWalk_le (surfaceMatchingGraph L T)
    (degree_surfaceMatchingGraph_le_twelve L T) hE₀ hm

/-- Fowler's explicit path-counting bound on `surfaceMatchingGraph n n`: there are at most
`3 * n² * 11 ^ (m - 1)` non-backtracking walks of length `m ≥ 1` starting at a directed boundary
edge in `surfaceBoundaryEdges n n` (`1206.0800v2`, p. 2). -/
theorem card_nonBacktrackingWalk_surfaceBoundary_le {n m : ℕ} (hm : 1 ≤ m) :
    ((surfaceMatchingGraph n n).nonBacktrackingWalksFromEdges
      (surfaceBoundaryEdges n n) m hm).card ≤ 3 * n ^ 2 * 11 ^ (m - 1) :=
  card_nonBacktrackingWalk_surfaceMatchingGraph_le (card_surfaceBoundaryEdges_square_le n) hm

/-- End-to-end Fowler eq. `expsup` theorem on the concrete 3D matching graph
`surfaceMatchingGraph L T`: for any set `E₀` of at most `3 * n²` directed starting edges, any
family `ℱ` of error paths of size at least `n + 1` realized by non-backtracking walks starting in
`E₀`, and any local stochastic edge noise at rate `0 ≤ ε < 1 / 484`, the logical failure
probability is at most `((3 * n²) / 11) * (22 * √ε) ^ (n + 1) / (1 - 22 * √ε)`. -/
theorem prob_logicalFail_surfaceMatchingGraph_le {L T n : ℕ}
    {w : Finset (surfaceMatchingGraph L T).edgeSet → ℝ} {ε : ℝ}
    (h : IsLocalStochastic w (fun _ => ε))
    {E₀ : Finset ((Fin L × Fin L × Fin T) × (Fin L × Fin L × Fin T))}
    (hE₀ : E₀.card ≤ 3 * n ^ 2)
    (ℱ : Finset (Finset (surfaceMatchingGraph L T).edgeSet))
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 484)
    (hd : ∀ P ∈ ℱ, n + 1 ≤ P.card)
    (hreal : ∀ P (hP : P ∈ ℱ),
      ∃ v ∈ (surfaceMatchingGraph L T).nonBacktrackingWalksFromEdges E₀ P.card
        (le_trans (Nat.succ_pos n) (hd P hP)),
        (surfaceMatchingGraph L T).walkEdgeFinset v = P) :
    ∑ Φ with ∃ P ∈ ℱ, P.card ≤ 2 * (P ∩ Φ).card, w Φ ≤
      ((3 * (n : ℝ) ^ 2) / 11) * (22 * Real.sqrt ε) ^ (n + 1) / (1 - 22 * Real.sqrt ε) := by
  refine prob_logicalFail_le_surface h ℱ hε0 hε ?_ hd
  intro m hm
  have hm1 : 1 ≤ m := le_trans (Nat.succ_pos n) hm
  have hcard :
      (ℱ.filter fun P => P.card = m).card ≤ 3 * n ^ 2 * 11 ^ (m - 1) := by
    refine SimpleGraph.card_edgeFamily_of_nonBacktracking_le (surfaceMatchingGraph L T)
      (degree_surfaceMatchingGraph_le_twelve L T) hE₀ ℱ hm1 ?_
    intro P hP hPm
    obtain ⟨v, hv, hveq⟩ := hreal P hP
    subst hPm
    exact ⟨v, hv, hveq⟩
  exact_mod_cast hcard

/-- Threshold theorem on the concrete graph `surfaceMatchingGraph n n` with the explicit
boundary-edge set `surfaceBoundaryEdges n n` (`≤ 3 * n²` proved from the 3D geometry). It keeps
three hypotheses: Fowler's edge rate `ε ≤ 14 * p / 5` below `p < 5 / 6776` (`hεp`, not proved for
an extraction circuit), the length of the error paths (`hd`), and that they are non-backtracking
walks from the boundary (`hreal`). For crossing paths,
`prob_crossingSimplePath_surfaceMatchingGraph_le` derives the last two. The theorem for the
circuit itself, without these hypotheses, is `FowlerCircuit.eightStep_logicalFail_le`. -/
theorem prob_logicalFail_surfaceMatchingGraph_boundary_le {n : ℕ}
    {w : Finset (surfaceMatchingGraph n n).edgeSet → ℝ} {ε p : ℝ}
    (h : IsLocalStochastic w (fun _ => ε))
    (ℱ : Finset (Finset (surfaceMatchingGraph n n).edgeSet))
    (hε0 : 0 ≤ ε) (hεp : ε ≤ 14 * p / 5) (hp : p < 5 / 6776)
    (hd : ∀ P ∈ ℱ, n + 1 ≤ P.card)
    (hreal : ∀ P (hP : P ∈ ℱ),
      ∃ v ∈ (surfaceMatchingGraph n n).nonBacktrackingWalksFromEdges
        (surfaceBoundaryEdges n n) P.card (le_trans (Nat.succ_pos n) (hd P hP)),
        (surfaceMatchingGraph n n).walkEdgeFinset v = P) :
    22 * Real.sqrt ε < 1 ∧
      ∑ Φ with ∃ P ∈ ℱ, P.card ≤ 2 * (P ∩ Φ).card, w Φ ≤
        ((3 * (n : ℝ) ^ 2) / 11) * (22 * Real.sqrt ε) ^ (n + 1) / (1 - 22 * Real.sqrt ε) := by
  have hε : ε < 1 / 484 := edgeRate_lt_inv_484_of_le_mul hεp hp
  exact ⟨(twentyTwo_mul_sqrt_lt_one_iff hε0).mpr hε,
    prob_logicalFail_surfaceMatchingGraph_le h (card_surfaceBoundaryEdges_square_le n)
      ℱ hε0 hε hd hreal⟩

/-- End-to-end geometric crossing-path theorem on `surfaceMatchingGraph L T` (`2 ≤ L`):
for any family `ℱ` of edge sets of simple paths starting with a boundary-entering edge in
`surfaceBoundaryEdges L T` (`x = 0 → x = 1`) and terminating on the opposite boundary face
`x = L - 1`, the minimum path length `L - 1 ≤ P.card`, the path count `≤ 3 * L * T * 11 ^ (m - 1)`,
and the degree bound `≤ 12` are all derived directly from the 3D lattice geometry, yielding
`P_fail ≤ ((3 * L * T) / 11) * (22 * √ε) ^ (L - 1) / (1 - 22 * √ε)` for all `0 ≤ ε < 1 / 484`. -/
theorem prob_crossingSimplePath_surfaceMatchingGraph_le {L T : ℕ} (hL : 2 ≤ L)
    {w : Finset (surfaceMatchingGraph L T).edgeSet → ℝ} {ε : ℝ}
    (h : IsLocalStochastic w (fun _ => ε))
    (ℱ : Finset (Finset (surfaceMatchingGraph L T).edgeSet))
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 484)
    (hcross : ∀ P ∈ ℱ,
      ∃ (m : ℕ) (hm : 1 ≤ m) (v : Fin (m + 1) → Fin L × Fin L × Fin T),
        (surfaceMatchingGraph L T).IsSimplePath v ∧
          (v ⟨0, by omega⟩, v ⟨1, by omega⟩) ∈ surfaceBoundaryEdges L T ∧
          (v (Fin.last m)).1.val = L - 1 ∧
          (surfaceMatchingGraph L T).walkEdgeFinset v = P) :
    ∑ Φ with ∃ P ∈ ℱ, P.card ≤ 2 * (P ∩ Φ).card, w Φ ≤
      ((3 * (L : ℝ) * (T : ℝ)) / 11) * (22 * Real.sqrt ε) ^ (L - 1) / (1 - 22 * Real.sqrt ε) := by
  have hd : ∀ P ∈ ℱ, L - 1 ≤ P.card := by
    intro P hP
    obtain ⟨m, hm, v, hsp, hbd, hend, rfl⟩ := hcross P hP
    rw [SimpleGraph.card_walkEdgeFinset_eq_of_isSimplePath hsp]
    have hstart : (v 0).1.val = 0 := (mem_filter.mp hbd).2.2.1
    exact length_ge_of_crossing v hsp.adj hstart hend
  have hr22 : 22 * Real.sqrt ε < 1 := (twentyTwo_mul_sqrt_lt_one_iff hε0).mpr hε
  have hr : 2 * (((12 : ℕ) : ℝ) - 1) * Real.sqrt ε < 1 := by
    have : 2 * (((12 : ℕ) : ℝ) - 1) * Real.sqrt ε = 22 * Real.sqrt ε := by norm_num
    linarith
  have hcount : ∀ m, L - 1 ≤ m →
      (#(ℱ.filter fun P => P.card = m) : ℝ) ≤
        (3 * (L : ℝ) * (T : ℝ)) * (((12 : ℕ) : ℝ) - 1) ^ (m - 1) := by
    intro m hm
    have hm1 : 1 ≤ m := by omega
    have hcard :
        (ℱ.filter fun P => P.card = m).card ≤ 3 * L * T * 11 ^ (m - 1) := by
      refine SimpleGraph.card_edgeFamily_of_nonBacktracking_le (surfaceMatchingGraph L T)
        (degree_surfaceMatchingGraph_le_twelve L T) (card_surfaceBoundaryEdges_le L T) ℱ hm1 ?_
      intro P hP hPm
      obtain ⟨m', hm', v, hsp, hbd, _, hveq⟩ := hcross P hP
      have hm_eq : m' = m := by
        rw [← hPm, ← hveq]
        exact (SimpleGraph.card_walkEdgeFinset_eq_of_isSimplePath hsp).symm
      subst hm_eq
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, hsp.isNonBacktrackingWalk, hbd⟩, hveq⟩
    have h11 : ((12 : ℕ) : ℝ) - 1 = 11 := by norm_num
    rw [h11]
    exact_mod_cast hcard
  have hres := prob_logicalFail_le_general (B := 3 * (L : ℝ) * (T : ℝ)) (d := L - 1) (Δ := 12)
    h ℱ (by omega) (by norm_num) (by positivity) hε0 hr hcount hd
  refine hres.trans_eq ?_
  norm_num

end Fowler
