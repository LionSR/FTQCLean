/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.ChromaticBounds
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Brooks' bound for non-regular connected graphs

**Theorem** (`BrooksNonregular.col_of_connected`). A connected finite graph with maximum degree at
most `Δ` and some vertex of degree less than `Δ` is `Δ`-colourable.

Every proper nonempty vertex set `t` has a vertex with a neighbour outside `t` (by
connectivity), hence fewer than `Δ` neighbours inside `t`; the whole vertex set has the vertex of
low degree. So the graph is `(Δ - 1)`-degenerate and the Szekeres–Wilf colouring applies. This is
the non-regular case of Brooks' theorem.

## References

* R. L. Brooks, *On colouring the nodes of a network*, Proc. Cambridge Philos. Soc. 37 (1941).
* L. Lovász, *Three short proofs in graph theory*, J. Combin. Theory Ser. B 19 (1975).
-/

open Finset PerfectGraph ChromaticBounds

namespace BrooksNonregular

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Neighbours inside `t` number at most the degree. -/
theorem card_filter_le_degree (t : Finset V) (v : V) : #(t.filter (G.Adj v)) ≤ G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact card_le_card fun w hw => (G.mem_neighborFinset v w).2 (mem_filter.1 hw).2

/-- A vertex with a neighbour outside `t` has fewer neighbours in `t` than its degree. -/
theorem card_filter_lt_degree {t : Finset V} {v w : V} (hvw : G.Adj v w)
    (hw : w ∉ t) : #(t.filter (G.Adj v)) < G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_lt_card ⟨fun u hu => (G.mem_neighborFinset v u).2 (mem_filter.1 hu).2,
    fun hsub => hw ?_⟩
  have := hsub ((G.mem_neighborFinset v w).2 hvw)
  exact (mem_filter.1 this).1

/-- **Brooks' bound, non-regular case.** -/
theorem col_of_connected (hconn : G.Connected) {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (hlow : ∃ v, G.degree v < Δ) : Col G univ Δ := by
  classical
  refine col_of_degenerate univ fun t _ ht => ?_
  by_cases htu : t = univ
  · obtain ⟨v, hv⟩ := hlow
    exact ⟨v, htu ▸ mem_univ v, (card_filter_le_degree t v).trans_lt hv⟩
  · obtain ⟨a, ha⟩ := ht
    obtain ⟨b, hb⟩ : ∃ b, b ∉ t := by
      by_contra h; push Not at h; exact htu (eq_univ_of_forall h)
    obtain ⟨p⟩ := hconn.preconnected a b
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (t : Set V) ha hb
    exact ⟨d.fst, hd1, (card_filter_lt_degree d.adj hd2).trans_le (hΔ _)⟩

/-- The chromatic number of a connected non-regular graph is at most its maximum degree. -/
theorem chi_le_of_connected (hconn : G.Connected) {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ)
    (hlow : ∃ v, G.degree v < Δ) : chi G univ ≤ Δ :=
  chi_le (col_of_connected hconn hΔ hlow)

end BrooksNonregular
