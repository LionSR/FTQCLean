/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Euler's theorem: existence of Eulerian circuits

Mathlib proves that a graph with an Eulerian trail has `0` or `2` vertices of odd degree
(`SimpleGraph.Walk.IsEulerian.card_odd_degree`). Its TODO is the converse. We prove the circuit
case. A connected finite graph in which every degree is even has an Eulerian circuit.

Take a longest trail `p : u ⟶ w`.

1. If `u ≠ w`, then `p` meets `w` an odd number of times. Since `deg w` is even, some edge at `w`
   is unused, and appending it gives a longer trail. Hence `p` is closed.
2. If some edge is unused, connectivity gives an unused edge `xy` with `x` on `p`. Rotating `p`
   to start at `x` and appending `xy` gives a longer trail. Hence `p` uses every edge.

* `EulerCircuit.exists_isEulerian` : the existence theorem.
* `EulerCircuit.exists_isEulerian_iff` : for connected `G`, an Eulerian circuit exists iff every
  degree is even.

## References

* L. Euler, *Solutio problematis ad geometriam situs pertinentis* (1736); C. Hierholzer (1873).
* R. Diestel, *Graph Theory*, 5th ed., Springer (2017), Theorem 1.8.1.
-/

open Finset

namespace EulerCircuit

open SimpleGraph Walk

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If a trail uses every edge at `v`, it meets `v` exactly `deg v` times. -/
theorem countP_eq_degree {u w v : V} {p : G.Walk u w} (hp : p.IsTrail)
    (h : ∀ y, G.Adj v y → s(v, y) ∈ p.edges) :
    p.edges.countP (fun e => v ∈ e) = G.degree v := by
  have hf : hp.edgesFinset.filter (v ∈ ·) = G.edgeFinset.filter (v ∈ ·) := by
    ext e
    simp only [mem_filter, mem_edgeFinset]
    constructor
    · rintro ⟨he, hv⟩
      exact ⟨p.edges_subset_edgeSet he, hv⟩
    · rintro ⟨he, hv⟩
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact ⟨h y he, hv⟩
  rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter, ← card_incidenceFinset_eq_degree,
    incidenceFinset_eq_filter, ← hf]
  simp [Finset.card_def]

/-- **Euler's theorem**: a connected finite graph in which every vertex has even degree has an
Eulerian circuit. -/
theorem exists_isEulerian (hconn : G.Connected) (heven : ∀ v, Even (G.degree v)) :
    ∃ u, ∃ p : G.Walk u u, p.IsEulerian := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, w, p, hp, hmax⟩ := Walk.exists_isTrail_forall_isTrail_length_le_length G
  -- Step 1: a longest trail is closed.
  have huw : u = w := by
    by_contra huw
    have hodd : ¬ Even (p.edges.countP fun e => w ∈ e) := by
      rw [hp.even_countP_edges_iff w]
      intro h
      exact (h huw).2 rfl
    by_cases hall : ∀ y, G.Adj w y → s(w, y) ∈ p.edges
    · exact hodd (countP_eq_degree hp hall ▸ heven w)
    · push Not at hall
      obtain ⟨y, hy, hmem⟩ := hall
      have := hmax _ _ _ (hp.concat hy hmem)
      rw [length_concat] at this
      omega
  subst huw
  refine ⟨u, p, (hp.isEulerian_iff).mpr ?_⟩
  refine Set.Subset.antisymm (fun e he => p.edges_subset_edgeSet he) fun e he => ?_
  by_contra hnot
  change e ∉ p.edges at hnot
  -- Step 2: some edge leaves the support of `p` unused.
  have hfront : ∃ x ∈ p.support, ∃ y, G.Adj x y ∧ s(x, y) ∉ p.edges := by
    by_contra hc
    push Not at hc
    have hclosed : ∀ a b (q : G.Walk a b), a ∈ p.support → b ∈ p.support := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj q ih =>
        intro ha
        exact ih (p.snd_mem_support_of_mem_edges (hc _ ha _ hadj))
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨q⟩ := hconn.preconnected u a
      exact hnot (hc a (hclosed _ _ q p.start_mem_support) b he)
  obtain ⟨x, hx, y, hxy, hmem⟩ := hfront
  have hrot := (isTrail_rotate hx).mpr hp
  have hmem' : s(x, y) ∉ (p.rotate x hx).edges := fun h =>
    hmem ((p.rotate_edges x hx).mem_iff.mp h)
  have hlen : (p.rotate x hx).length = p.length := by
    rw [← length_edges, ← length_edges, (p.rotate_edges x hx).perm.length_eq]
  have := hmax _ _ _ (hrot.concat hxy hmem')
  rw [length_concat, hlen] at this
  omega

/-- **Euler's theorem** (iff form): a connected finite graph has an Eulerian circuit iff every
vertex has even degree. -/
theorem exists_isEulerian_iff (hconn : G.Connected) :
    (∃ u, ∃ p : G.Walk u u, p.IsEulerian) ↔ ∀ v, Even (G.degree v) := by
  refine ⟨fun ⟨u, p, hp⟩ v => ?_, exists_isEulerian hconn⟩
  rw [hp.even_degree_iff]
  intro h
  exact absurd rfl h

end EulerCircuit
