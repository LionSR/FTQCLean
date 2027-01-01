/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Graphs.SRGIntegrality

/-!
# The Hoffman–Singleton theorem

A *Moore graph of diameter `2`* is a `k`-regular graph in which adjacent vertices have no common
neighbour and distinct non-adjacent vertices have exactly one (girth `5`, diameter `2`).

**Theorem** (`HoffmanSingleton.degree_mem`). A Moore graph of diameter `2` has `k² + 1` vertices
(`HoffmanSingleton.card_eq`) and degree `k ∈ {0, 1, 2, 3, 7, 57}`. The pentagon (`k = 2`), the
Petersen graph (`k = 3`) and the Hoffman–Singleton graph (`k = 7`) exist; `k = 57` is open.

**Proof.** A Moore graph is strongly regular with parameters `(n, k, 0, 1)`
(`HoffmanSingleton.isSRGWith`), and the parameter relation gives `n = k² + 1`. By the integrality
condition (`SRGIntegrality.exists_sq_eq_and_dvd`) either `k² = 2k`, or `4k - 3 = s²` with
`s ∣ k² - 2k`. Then `16 (k² - 2k) = s⁴ - 2 s² - 15` forces `s ∣ 15`, so `s ∈ {1, 3, 5, 15}` and
`k ∈ {1, 3, 7, 57}`.

## References

* A. J. Hoffman and R. R. Singleton, *On Moore graphs with diameters 2 and 3*, IBM J. Res. Dev.
  4 (1960).
* C. Godsil and G. Royle, *Algebraic Graph Theory*, §5.8.
-/

open Finset SimpleGraph

namespace HoffmanSingleton

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}

/-- A Moore graph of degree `k` and diameter `2` is strongly regular with parameters
`(n, k, 0, 1)`. -/
theorem isSRGWith (hreg : G.IsRegularOfDegree k)
    (hcommon : ∀ u v, u ≠ v →
      #(G.neighborFinset u ∩ G.neighborFinset v) = if G.Adj u v then 0 else 1) :
    G.IsSRGWith (Fintype.card V) k 0 1 where
  card := rfl
  regular := hreg
  of_adj u v h := by
    rw [SRGIntegrality.card_commonNeighbors_eq, hcommon u v h.ne, ite_eq_left h]
  of_not_adj u v huv h := by
    rw [SRGIntegrality.card_commonNeighbors_eq, hcommon u v huv, ite_eq_right h]

/-- **A Moore graph of degree `k` and diameter `2` has `k² + 1` vertices.** -/
theorem card_eq [Nonempty V] (hreg : G.IsRegularOfDegree k)
    (hcommon : ∀ u v, u ≠ v →
      #(G.neighborFinset u ∩ G.neighborFinset v) = if G.Adj u v then 0 else 1) :
    Fintype.card V = k ^ 2 + 1 := by
  have h := SRGIntegrality.param (isSRGWith G hreg hcommon)
  have : (Fintype.card V : ℝ) = (k ^ 2 + 1 : ℕ) := by push_cast at h ⊢; linarith
  exact_mod_cast this

/-- **The Hoffman–Singleton theorem.** A Moore graph of diameter `2` has degree
`k ∈ {0, 1, 2, 3, 7, 57}`. -/
theorem degree_mem [Nonempty V] (hreg : G.IsRegularOfDegree k)
    (hcommon : ∀ u v, u ≠ v →
      #(G.neighborFinset u ∩ G.neighborFinset v) = if G.Adj u v then 0 else 1) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 57 := by
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · exact Or.inl hk0
  by_cases hk2 : k = 2
  · exact Or.inr (Or.inr (Or.inl hk2))
  have hn : ((Fintype.card V : ℕ) : ℤ) = k ^ 2 + 1 := by exact_mod_cast card_eq G hreg hcommon
  obtain ⟨s, hs, c, hc⟩ := SRGIntegrality.exists_sq_eq_and_dvd (isSRGWith G hreg hcommon)
    (by push_cast; omega) (by
      rw [hn]
      push_cast
      intro h0
      have : (k : ℤ) * (k - 2) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> omega)
  rw [hn] at hc
  push_cast at hs hc
  have h4k : (4 * k : ℤ) = s ^ 2 + 3 := by linarith
  -- `s ∣ 15`
  have hdvd : (s : ℤ) ∣ 15 := by
    refine ⟨s ^ 3 - 2 * s + 16 * c, ?_⟩
    have : (16 : ℤ) * (k ^ 2 - 2 * k) = (4 * k) ^ 2 - 8 * (4 * k) := by ring
    rw [h4k] at this
    linear_combination this + 16 * hc
  have hs15 : s ∈ Nat.divisors 15 := Nat.mem_divisors.2 ⟨by exact_mod_cast hdvd, by norm_num⟩
  have hdiv : Nat.divisors 15 = {1, 3, 5, 15} := by decide
  rw [hdiv] at hs15
  simp only [mem_insert, mem_singleton] at hs15
  rcases hs15 with rfl | rfl | rfl | rfl <;> push_cast at h4k <;> omega

end HoffmanSingleton
