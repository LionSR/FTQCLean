/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.VeblenCycles
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

/-!
# Even graphs have no bridges

By Veblen's theorem (`VeblenCycles.exists_cycle_decomposition`), every edge of a finite graph in
which all degrees are even lies on a cycle, so it is not a bridge. Hence a connected even graph is
`2`-edge-connected; in particular so is every graph admitting an Eulerian circuit.

## Main results

* `EvenBridgeless.exists_isCycle_mem_edges`: every edge of an even graph lies on a cycle.
* `EvenBridgeless.not_isBridge`: no edge of an even graph is a bridge.
* `EvenBridgeless.isEdgeConnected_two`: connected even graphs are `2`-edge-connected.
-/

open SimpleGraph

namespace EvenBridgeless

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every edge of a finite graph with all degrees even lies on a cycle. -/
theorem exists_isCycle_mem_edges (heven : ∀ v, Even (G.degree v)) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ e ∈ c.edges := by
  obtain ⟨l, hlc, -, hcov⟩ := VeblenCycles.exists_cycle_decomposition G heven
  obtain ⟨c, hc, hec⟩ := (hcov e).1 he
  exact ⟨c.1, c.2, hlc c hc, hec⟩

/-- No edge of a finite graph with all degrees even is a bridge. -/
theorem not_isBridge (heven : ∀ v, Even (G.degree v)) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ¬ G.IsBridge e := by
  rw [isBridge_iff_forall_cycle_notMem he]
  intro h
  obtain ⟨u, c, hc, hec⟩ := exists_isCycle_mem_edges heven he
  exact h c hc hec

/-- A connected finite graph with all degrees even is `2`-edge-connected. -/
theorem isEdgeConnected_two (hconn : G.Connected) (heven : ∀ v, Even (G.degree v)) :
    G.IsEdgeConnected 2 := by
  rw [isEdgeConnected_two_iff_forall_not_isBridge]
  intro e
  by_cases he : e ∈ G.edgeSet
  · exact not_isBridge heven he
  · induction e using Sym2.ind with
    | _ u v =>
    rw [isBridge_iff, not_not]
    have hdel : G.deleteEdges {s(u, v)} = G := by
      rw [deleteEdges_eq_self, Set.disjoint_singleton_right]
      exact he
    rw [hdel]
    exact hconn.preconnected u v

end EvenBridgeless
