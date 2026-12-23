/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-!
# Dense graphs have subgraphs of large minimum degree

**Theorem** (`DenseCore.exists_core`). If `G[s]` has average degree at least `2 k` with `k ≥ 1`,
that is at least `k |s|` edges, then some nonempty `t ⊆ s` induces a subgraph of minimum degree
greater than `k`. Hence a graph with `m ≥ k n` edges is not `k`-degenerate
(`DenseCore.exists_core_of_card_edgeFinset`).

**Proof.** Delete vertices of degree at most `k` one at a time. Each deletion removes at most `k`
edges and one vertex, so `e ≥ k |s|` is preserved. It forces `|s| ≥ 2`, since one vertex spans no
edge; so the process stops at a nonempty set with all degrees above `k`.

Edges are counted as ordered adjacent pairs, `E(s) = ∑_{v ∈ s} d_s(v)` (`DenseCore.E`).
-/

open Finset

namespace DenseCore

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (G) in
/-- Twice the number of edges of `G[s]`: the sum of the degrees in `G[s]`. -/
def E (s : Finset V) : ℕ := ∑ u ∈ s, #(s.filter (G.Adj u))

omit [DecidableEq V] in
theorem E_eq (s : Finset V) : E G s = ∑ u ∈ s, ∑ w ∈ s, if G.Adj u w then 1 else 0 := by
  unfold E
  exact sum_congr rfl fun u _ => card_filter _ _

/-- Deleting `v` removes `2 d_s(v)` from `E`. -/
theorem E_erase {s : Finset V} {v : V} (hv : v ∈ s) :
    E G s = E G (s.erase v) + 2 * #(s.filter (G.Adj v)) := by
  have hrow : ∀ u, (∑ w ∈ s, if G.Adj u w then 1 else 0) =
      (if G.Adj u v then 1 else 0) + ∑ w ∈ s.erase v, if G.Adj u w then 1 else 0 :=
    fun u => (add_sum_erase _ _ hv).symm
  have hcol : ∑ u ∈ s.erase v, (if G.Adj u v then 1 else 0) =
      ∑ w ∈ s, if G.Adj v w then 1 else 0 := by
    rw [← add_sum_erase _ _ hv]
    simp only [G.loopless.irrefl v, ↓reduceIte, zero_add]
    exact sum_congr rfl fun u _ => by simp only [G.adj_comm u v]
  rw [E_eq, E_eq, ← add_sum_erase _ _ hv, card_filter]
  rw [sum_congr rfl fun u (_ : u ∈ s.erase v) => hrow u, sum_add_distrib, hcol]
  omega

omit [DecidableEq V] in
/-- **Dense cores.** If `k ≥ 1` and `G[s]` has at least `k |s|` edges, some nonempty `t ⊆ s`
induces a subgraph of minimum degree greater than `k`. -/
theorem exists_core {k : ℕ} (hk : 1 ≤ k) (s : Finset V) (hs : s.Nonempty)
    (h : 2 * k * #s ≤ E G s) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ v ∈ t, k < #(t.filter (G.Adj v)) := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
  by_cases hlow : ∃ v ∈ s, #(s.filter (G.Adj v)) ≤ k
  · obtain ⟨v, hv, hdeg⟩ := hlow
    have herase := E_erase (G := G) hv
    have hc := card_erase_add_one hv
    have hne : (s.erase v).Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro he
      have hsv : s = {v} := by
        rw [← insert_erase hv, he]; rfl
      have : #(s.filter (G.Adj v)) = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro w hw
        rw [hsv, mem_singleton] at hw
        rw [hw]
        exact G.loopless.irrefl v
      rw [herase, he, this] at h
      simp only [E, sum_empty, mul_zero, add_zero] at h
      have h1 : 1 ≤ #s := hs.card_pos
      nlinarith
    obtain ⟨t, hts, htne, ht⟩ := ih (s.erase v) (erase_ssubset hv) hne (by
      rw [← hc, herase] at h
      linarith)
    exact ⟨t, hts.trans (erase_subset _ _), htne, ht⟩
  · push Not at hlow
    exact ⟨s, Subset.rfl, hs, hlow⟩

omit [DecidableEq V] in
/-- A nonempty graph with `m ≥ k n` edges, `k ≥ 1`, has an induced subgraph of minimum degree
greater than `k`: it is not `k`-degenerate. -/
theorem exists_core_of_card_edgeFinset [Fintype V] [Nonempty V] {k : ℕ} (hk : 1 ≤ k)
    (h : k * Fintype.card V ≤ #G.edgeFinset) :
    ∃ t : Finset V, t.Nonempty ∧ ∀ v ∈ t, k < #(t.filter (G.Adj v)) := by
  classical
  have hE : E G univ = 2 * #G.edgeFinset := by
    rw [← G.sum_degrees_eq_twice_card_edges, E]
    refine sum_congr rfl fun u _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  obtain ⟨t, -, ht⟩ := exists_core (G := G) hk univ univ_nonempty (by
    rw [hE, card_univ]; linarith)
  exact ⟨t, ht⟩

end DenseCore
