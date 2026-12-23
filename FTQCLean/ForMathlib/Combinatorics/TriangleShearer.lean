/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.Shearer
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Triangles versus edges via Shearer's lemma

A graph with `m` edges has at most `(2m)^(3/2)` ordered triangles: if `t` counts the triples
`(x, y, z)` of pairwise adjacent vertices, then `t² ≤ (2m)³`. Each of the three projections of
the set of ordered triangles onto two coordinates lands in the `2m` ordered adjacent pairs, so
this is the discrete Loomis–Whitney inequality.

## Main results

* `TriangleShearer.card_adjPairs`: there are `2m` ordered adjacent pairs.
* `TriangleShearer.card_triangles_sq_le`: `t² ≤ (2m)³`.
-/

open Finset DiscreteEntropy

namespace TriangleShearer

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Ordered adjacent pairs. -/
def adjPairs : Finset (V × V) := univ.filter fun p => G.Adj p.1 p.2

/-- Ordered triangles: triples of pairwise adjacent vertices. -/
def triangles : Finset (Fin 3 → V) :=
  univ.filter fun x => G.Adj (x 0) (x 1) ∧ G.Adj (x 1) (x 2) ∧ G.Adj (x 0) (x 2)

theorem card_adjPairs : #(adjPairs G) = 2 * #G.edgeFinset := by
  rw [← G.sum_degrees_eq_twice_card_edges, adjPairs, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]

theorem adj_of_mem {x : Fin 3 → V} (hx : x ∈ triangles G) (j : Fin 3) :
    G.Adj (x (j + 1)) (x (j + 2)) := by
  obtain ⟨h01, h12, h02⟩ := (mem_filter.1 hx).2
  fin_cases j
  · exact h12
  · exact h02.symm
  · exact h01

/-- Each two-coordinate projection of the ordered triangles has at most `2m` elements. -/
theorem card_image_res_le [DecidableEq V] (j : Fin 3) :
    #((triangles G).image (res (univ.erase j))) ≤ 2 * #G.edgeFinset := by
  rw [← card_adjPairs]
  have ha : j + 1 ∈ univ.erase j := mem_erase.2 ⟨by fin_cases j <;> decide, mem_univ _⟩
  have hb : j + 2 ∈ univ.erase j := mem_erase.2 ⟨by fin_cases j <;> decide, mem_univ _⟩
  let f : (↥(univ.erase j) → V) → V × V := fun y => (y ⟨_, ha⟩, y ⟨_, hb⟩)
  refine card_le_card_of_injOn f (fun y hy => ?_) fun y _ y' _ hyy => ?_
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [mem_coe, adjPairs, mem_filter]
    exact ⟨mem_univ _, adj_of_mem G hx j⟩
  · simp only [f, Prod.mk.injEq] at hyy
    funext i
    have hi : i.val = j + 1 ∨ i.val = j + 2 := by
      have := (mem_erase.1 i.property).1
      revert this
      generalize i.val = k
      fin_cases j <;> fin_cases k <;> decide
    rcases hi with hi | hi
    · have : i = ⟨_, ha⟩ := Subtype.ext hi
      rw [this]
      exact hyy.1
    · have : i = ⟨_, hb⟩ := Subtype.ext hi
      rw [this]
      exact hyy.2

/-- **Triangles versus edges.** The number `t` of ordered triangles satisfies `t² ≤ (2m)³`. -/
theorem card_triangles_sq_le : #(triangles G) ^ 2 ≤ (2 * #G.edgeFinset) ^ 3 := by
  classical
  rcases (triangles G).eq_empty_or_nonempty with h | hne
  · simp [h]
  have := card_pow_le_prod_card_image_erase hne
  rw [Fintype.card_fin] at this
  refine this.trans ?_
  calc ∏ i, #((triangles G).image (res (univ.erase i)))
      ≤ ∏ _i : Fin 3, 2 * #G.edgeFinset := prod_le_prod fun i _ => card_image_res_le G i
    _ = (2 * #G.edgeFinset) ^ 3 := by simp

end TriangleShearer
