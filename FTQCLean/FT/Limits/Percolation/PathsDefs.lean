/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.LocalStochastic

/-!
# Definitions of the gate graph and of the reach of an open cluster

The definitions that the statements of `PercolationUpperBound.MultiGraph.prob_reach_le_pow`,
`PercolationUpperBound.MultiGraph.gateGraph_pauli_reach_le` and
`PercolationUpperBound.MultiGraph.re_entFid_le_of_coupling` use about the gate graph, kept apart
from the proofs in `FTQCLean.FT.Limits.Percolation.Paths` so that a reader can check the
statements in `comparator/FTQCComparator/PercolationUpperBound/Challenge.lean` against this file.

The **gate graph** of a circuit with a fixed schedule is a finite multigraph: its vertices are
the gates (and the preparations, measurements and inputs), its edges are the wire segments
between consecutive locations on the same qubit. A gate on `k` qubits has degree `2 k`. A wire
segment is *open* when the noise of its time step does not act as an entanglement-breaking
channel. A time function `τ` changes by at most one along every edge.

## Main definitions

* `PercolationUpperBound.MultiGraph`: a finite multigraph, by the ends of its edges.
* `MultiGraph.Valid`, `MultiGraph.endpoint`: walks as lists of edges.
* `MultiGraph.TimeLipschitz`: a time function.
* `MultiGraph.incSet`: the edges at a vertex.
* `MultiGraph.ReachesTime`: the open cluster of a vertex reaches a given time.
-/

open Finset

namespace PercolationUpperBound

/-- A finite multigraph on the vertices `V` with edges `Loc`: every edge has two ends, `src`
and `dst` (equal for a loop). Parallel edges are allowed. -/
structure MultiGraph (V Loc : Type*) where
  /-- The first end of an edge (for a wire segment, the earlier location). -/
  src : Loc → V
  /-- The second end of an edge (for a wire segment, the later location). -/
  dst : Loc → V

namespace MultiGraph

variable {V Loc : Type*} [DecidableEq V] (G : MultiGraph V Loc)

/-- The edge `e` has `u` as an end. -/
def Inc (e : Loc) (u : V) : Prop := G.src e = u ∨ G.dst e = u

/-- The end of `e` other than `u` (the second end if `u` is the first one). -/
def other (u : V) (e : Loc) : V := if G.src e = u then G.dst e else G.src e

/-- The vertex reached from `u` along the edges of `l`. -/
def endpoint (u : V) (l : List Loc) : V := l.foldl G.other u

/-- The list of edges `l` is a walk starting at `u`: every edge has the current vertex as an
end. -/
def Valid : V → List Loc → Prop
  | _, [] => True
  | u, e :: l => G.Inc e u ∧ Valid (G.other u e) l

/-- Along an edge the time changes by at most one. -/
def TimeLipschitz (τ : V → ℤ) : Prop :=
  ∀ e, τ (G.dst e) ≤ τ (G.src e) + 1 ∧ τ (G.src e) ≤ τ (G.dst e) + 1

variable [Fintype Loc] [DecidableEq Loc]

/-- The edges having `u` as an end. -/
def incSet (u : V) : Finset Loc := univ.filter fun e => G.src e = u ∨ G.dst e = u

/-- The open cluster of `u` *reaches time `T`* in the configuration `Φ` of open edges: some walk
from `u` along open edges ends at a vertex of time at least `T`. -/
def ReachesTime (τ : V → ℤ) (u : V) (T : ℤ) (Φ : Finset Loc) : Prop :=
  ∃ l, G.Valid u l ∧ (∀ e ∈ l, e ∈ Φ) ∧ T ≤ τ (G.endpoint u l)

end MultiGraph

end PercolationUpperBound
