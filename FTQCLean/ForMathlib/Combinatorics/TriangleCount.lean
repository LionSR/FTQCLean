/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith

/-!
# Many edges force many triangles

**Theorem** (`TriangleCount.card_triangles_ge`; Nordhaus and Stewart 1963, Moon and Moser 1962). A
graph with `n` vertices and `m` edges has at least `m (4 m - n²) / (3 n)` triangles: the number
`T` of ordered triples of mutually adjacent vertices (six per triangle) satisfies
`8 m² ≤ n T + 2 m n²`. In particular a graph with more than `n² / 4` edges has a triangle
(Mantel).

**Proof.** Two adjacent vertices `u, v` have at least `d(u) + d(v) - n` common neighbours. Summing
over the `2 m` ordered edges, `T ≥ 2 ∑ d(v)² - 2 m n`, and `n ∑ d(v)² ≥ (∑ d(v))² = 4 m²` by the
Cauchy–Schwarz inequality.

## References

* E. A. Nordhaus and B. M. Stewart, *Triangles in an ordinary graph*, Canad. J. Math. 15 (1963).
* J. W. Moon and L. Moser, *On a problem of Turán*, Magyar Tud. Akad. Mat. Kutató Int. Közl. 7
  (1962).
-/

open Finset

namespace TriangleCount

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The ordered triples of mutually adjacent vertices: six per triangle. -/
def triangles : Finset (V × V × V) :=
  {t | G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2}

theorem card_triangles :
    #(triangles G) = ∑ u, ∑ v, if G.Adj u v then #(G.neighborFinset u ∩ G.neighborFinset v)
      else 0 := by
  rw [triangles, card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with h
  · rw [← card_filter]
    congr 1
    ext w
    simp [h]
  · simp [h]

omit [DecidableEq V] in
theorem degree_eq_sum (u : V) : G.degree u = ∑ v, if G.Adj u v then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_filter]

omit [DecidableEq V] in
/-- **Nordhaus–Stewart, Moon–Moser.** `8 m² ≤ n T + 2 m n²`. -/
theorem card_triangles_ge :
    8 * #G.edgeFinset ^ 2 ≤
      Fintype.card V * #(triangles G) + 2 * #G.edgeFinset * Fintype.card V ^ 2 := by
  classical
  set n := Fintype.card V
  set m := #G.edgeFinset
  -- common neighbours of adjacent vertices
  have hcommon : ∀ u v, G.degree u + G.degree v ≤
      #(G.neighborFinset u ∩ G.neighborFinset v) + n := fun u v => by
    have := card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
    have hle := card_le_univ (G.neighborFinset u ∪ G.neighborFinset v)
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
      at this
    omega
  have hsum : ∑ u, ∑ v, (if G.Adj u v then G.degree u + G.degree v else 0) ≤
      #(triangles G) + ∑ u, ∑ v, (if G.Adj u v then n else 0) := by
    rw [card_triangles, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    split_ifs
    · exact hcommon u v
    · simp
  -- the left side is `2 ∑ d²`
  have hleft : ∑ u, ∑ v, (if G.Adj u v then G.degree u + G.degree v else 0) =
      2 * ∑ u, G.degree u ^ 2 := by
    have h1 : ∑ u, ∑ v, (if G.Adj u v then G.degree u else 0) = ∑ u, G.degree u ^ 2 := by
      refine sum_congr rfl fun u _ => ?_
      rw [sq, degree_eq_sum G u, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    have h2 : ∑ u, ∑ v, (if G.Adj u v then G.degree v else 0) = ∑ u, G.degree u ^ 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [sq, degree_eq_sum G v, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      by_cases h : G.Adj u v
      · simp [h, h.symm]
      · simp [h, show ¬ G.Adj v u from fun h' => h h'.symm]
    have : ∀ u v, (if G.Adj u v then G.degree u + G.degree v else 0) =
        (if G.Adj u v then G.degree u else 0) + (if G.Adj u v then G.degree v else 0) :=
      fun u v => by split_ifs <;> simp
    simp_rw [this, sum_add_distrib]
    rw [h1, h2, two_mul]
  have hright : ∑ u, ∑ v, (if G.Adj u v then n else 0) = n * (2 * m) := by
    rw [← G.sum_degrees_eq_twice_card_edges, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [degree_eq_sum G u, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [hleft, hright] at hsum
  -- Cauchy–Schwarz
  have hcs : (2 * m) ^ 2 ≤ n * ∑ u, G.degree u ^ 2 := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun u => G.degree u)
  have := Nat.mul_le_mul_left n hsum
  nlinarith

omit [DecidableEq V] in
/-- **Mantel.** A graph with more than `n² / 4` edges has a triangle. -/
theorem triangles_nonempty (h : Fintype.card V ^ 2 < 4 * #G.edgeFinset) :
    (triangles G).Nonempty := by
  rw [← ne_empty_iff_nonempty]
  intro h0
  have := card_triangles_ge G
  rw [h0, card_empty, mul_zero, zero_add] at this
  have hm : 0 < #G.edgeFinset := by
    rcases Nat.eq_zero_or_pos #G.edgeFinset with h' | h'
    · rw [h'] at h; omega
    · exact h'
  nlinarith

end TriangleCount
