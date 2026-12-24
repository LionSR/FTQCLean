/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.GraphWalks
import FTQCLean.ForMathlib.LinearAlgebra.GraphSpectrumBounds
import FTQCLean.ForMathlib.LinearAlgebra.PerronFrobeniusSymm
import FTQCLean.ForMathlib.Combinatorics.TriangleCount

/-!
# Triangles and the adjacency spectrum

Let `G` have `m` edges and adjacency eigenvalues `λ₀ ≥ λ₁ ≥ ⋯`.

* `card_triangles_eq`: the number of ordered triangles (six per triangle) is `∑ⱼ λⱼ³`.
* `card_triangles_le`: the number of ordered triangles is at most `2 m λ₀`, so `G` has at most
  `m λ₀ / 3` triangles.
* `nosal` (**Nosal 1970**): a triangle-free graph has `λ₀² ≤ m`.

**Proof of Nosal's theorem.** If `G` is triangle-free then `∑ λⱼ³ = 0`, so
`λ₀³ = -∑_{j ≠ 0} λⱼ³ ≤ ∑_{j ≠ 0} |λⱼ|³ ≤ λ₀ ∑_{j ≠ 0} λⱼ² = λ₀ (2 m - λ₀²)`, using
`|λⱼ| ≤ λ₀` (Perron–Frobenius). Hence `λ₀³ ≤ m λ₀`.

## References

* E. Nosal, *Eigenvalues of graphs*, Master's thesis, University of Calgary (1970).
* V. Nikiforov, *Some new results in extremal graph theory*, Surveys in Combinatorics (2011).
-/

open RCLike Module Finset Matrix

namespace SpectralTriangles

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hG : (G.adjMatrix ℝ).toEuclideanLin.IsSymmetric)

/-- The ordered triangles are counted by the trace of `A³`. -/
theorem card_triangles_eq_trace :
    (#(TriangleCount.triangles G) : ℝ) = (G.adjMatrix ℝ ^ 3).trace := by
  rw [TriangleCount.triangles, card_filter, Fintype.sum_prod_type, Matrix.trace, pow_three]
  push_cast
  refine sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type, diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun v _ => ?_
  rw [Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [SimpleGraph.adjMatrix_apply]
  by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj u w <;> by_cases h3 : G.Adj v w <;>
    simp [h1, h2, h3, G.adj_comm w u]

include hG in
/-- The number of ordered triangles is `∑ⱼ λⱼ³`. -/
theorem card_triangles_eq : (#(TriangleCount.triangles G) : ℝ) = ∑ j, hG.eigenvalues hn j ^ 3 := by
  rw [card_triangles_eq_trace, ← GraphWalks.re_trace_pow hn hG 3, ← GraphWalks.toEuclideanLin_pow,
    GraphWalks.re_trace_toEuclideanLin]

include hG in
/-- The number of ordered triangles is at most `2 m λ₀`. -/
theorem card_triangles_le (hpos : 0 < n) :
    (#(TriangleCount.triangles G) : ℝ) ≤ 2 * #G.edgeFinset * hG.eigenvalues hn ⟨0, hpos⟩ := by
  rw [card_triangles_eq G hn hG, ← GraphSpectrumBounds.sum_sq_eigenvalues G hn hG, sum_mul]
  refine sum_le_sum fun j _ => ?_
  have hle : hG.eigenvalues hn j ≤ hG.eigenvalues hn ⟨0, hpos⟩ :=
    hG.eigenvalues_antitone hn (show (⟨0, hpos⟩ : Fin n) ≤ j from Nat.zero_le _)
  have := mul_le_mul_of_nonneg_left hle (sq_nonneg (hG.eigenvalues hn j))
  linarith [show hG.eigenvalues hn j ^ 3 = hG.eigenvalues hn j ^ 2 * hG.eigenvalues hn j by ring]

include hG in
/-- **Nosal's theorem**: a triangle-free graph satisfies `λ₀² ≤ m`. -/
theorem nosal (hpos : 0 < n) (hfree : TriangleCount.triangles G = ∅) :
    hG.eigenvalues hn ⟨0, hpos⟩ ^ 2 ≤ #G.edgeFinset := by
  set l := hG.eigenvalues hn with hl
  set z : Fin n := ⟨0, hpos⟩
  have h3 := card_triangles_eq G hn hG
  have h2 := GraphSpectrumBounds.sum_sq_eigenvalues G hn hG
  rw [hfree, card_empty, Nat.cast_zero, ← add_sum_erase _ _ (mem_univ z)] at h3
  rw [← add_sum_erase _ _ (mem_univ z)] at h2
  have habs : ∀ j, |l j| ≤ l z := fun j =>
    PerronFrobeniusSymm.abs_eigenvalue_le hn hG (PerronFrobeniusSymm.adjMatrix_nonneg G) hpos j
  have hz : 0 ≤ l z := (abs_nonneg _).trans (habs z)
  have hbound : -∑ j ∈ univ.erase z, l j ^ 3 ≤ l z * ∑ j ∈ univ.erase z, l j ^ 2 := by
    rw [← sum_neg_distrib, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have h1 : -(l j ^ 3) ≤ |l j| * l j ^ 2 := by
      have := neg_abs_le (l j)
      have h0 := sq_nonneg (l j)
      nlinarith [abs_nonneg (l j), le_abs_self (l j)]
    exact h1.trans (mul_le_mul_of_nonneg_right (habs j) (sq_nonneg _))
  have key : l z ^ 3 ≤ l z * (2 * #G.edgeFinset - l z ^ 2) := by
    have e1 : l z ^ 3 = -∑ j ∈ univ.erase z, l j ^ 3 := by linarith
    have e2 : ∑ j ∈ univ.erase z, l j ^ 2 = 2 * #G.edgeFinset - l z ^ 2 := by linarith
    rw [e1, ← e2]; exact hbound
  rcases hz.lt_or_eq with hz' | hz'
  · nlinarith
  · have h0 : (0 : ℝ) ≤ #G.edgeFinset := Nat.cast_nonneg _
    nlinarith

end SpectralTriangles
