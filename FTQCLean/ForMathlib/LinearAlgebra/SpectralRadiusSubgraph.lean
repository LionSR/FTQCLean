/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.GraphSpectrumBounds
import FTQCLean.ForMathlib.LinearAlgebra.PerronFrobeniusSymm
import FTQCLean.ForMathlib.LinearAlgebra.RichardsonIteration
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Lower bounds on the spectral radius from subgraphs

Let `λ₀` be the largest adjacency eigenvalue of `G`.

* `sum_adj_le` : for every vertex set `S`, `∑_{i, j ∈ S} [i ∼ j] ≤ λ₀ |S|`, i.e. `λ₀` is at least
  the average degree of every induced subgraph (test the Rayleigh quotient on `𝟙_S`);
* `clique_le` : `ω(G) - 1 ≤ λ₀` (Wilf);
* `sqrt_maxDegree_le` : `√Δ ≤ λ₀`, since `Δ = ‖A e_v‖² ≤ λ₀² ‖e_v‖²`.

## References

* H. S. Wilf, *Spectral bounds for the clique and independence numbers of graphs*, J. Combin.
  Theory Ser. B 40 (1986).
* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  Cambridge University Press (2010), §3.2.
-/

open RCLike Module Finset Matrix

namespace SpectralRadiusSubgraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hG : (G.adjMatrix ℝ).toEuclideanLin.IsSymmetric)

/-- The indicator vector of `S`. -/
noncomputable def ind (S : Finset V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i => if i ∈ S then 1 else 0

lemma inner_ind (S : Finset V) :
    inner ℝ ((G.adjMatrix ℝ).toEuclideanLin (ind S)) (ind S) =
      ∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then (1 : ℝ) else 0 := by
  rw [PerronFrobeniusSymm.inner_toEuclideanLin, ← sum_filter_add_sum_filter_not univ (· ∈ S)]
  simp only [filter_mem_eq_inter, univ_inter]
  rw [sum_eq_zero (s := filter (· ∉ S) univ) fun i hi => by
    rw [mem_filter] at hi
    exact sum_eq_zero fun j _ => by simp [ind, hi.2], add_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter_add_sum_filter_not univ (· ∈ S)]
  simp only [filter_mem_eq_inter, univ_inter]
  rw [sum_eq_zero (s := filter (· ∉ S) univ) fun j hj => by
    rw [mem_filter] at hj
    simp [ind, hj.2], add_zero]
  exact sum_congr rfl fun j hj => by simp [ind, hi, hj, SimpleGraph.adjMatrix_apply]

lemma norm_sq_ind (S : Finset V) : ‖ind S‖ ^ 2 = #S := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [ind, apply_ite (· ^ 2)]

include hG in
/-- `λ₀` is at least the average degree of every induced subgraph. -/
theorem sum_adj_le (hpos : 0 < n) (S : Finset V) :
    ∑ i ∈ S, ∑ j ∈ S, (if G.Adj i j then (1 : ℝ) else 0) ≤ hG.eigenvalues hn ⟨0, hpos⟩ * #S := by
  have h := CourantFischer.le_max hn hpos hG (ind S)
  rwa [re_to_real, inner_ind, norm_sq_ind] at h

include hG in
/-- **Wilf**: a `k`-clique forces `k - 1 ≤ λ₀`. -/
theorem clique_le (hpos : 0 < n) {S : Finset V} {k : ℕ} (hS : G.IsNClique k S) (hk : 0 < k) :
    (k : ℝ) - 1 ≤ hG.eigenvalues hn ⟨0, hpos⟩ := by
  have h := sum_adj_le G hn hG hpos S
  have hrow : ∀ i ∈ S, ∑ j ∈ S, (if G.Adj i j then (1 : ℝ) else 0) = k - 1 := fun i hi => by
    rw [← sum_erase_add _ _ hi, ite_eq_right (G.irrefl), add_zero,
      sum_congr rfl fun j hj =>
        ite_eq_left (hS.isClique (mem_coe.2 hi) (mem_coe.2 (mem_of_mem_erase hj))
        (ne_of_mem_erase hj).symm), sum_const, card_erase_of_mem hi, hS.card_eq, nsmul_eq_mul,
          mul_one,
      Nat.cast_sub (by omega), Nat.cast_one]
  rw [sum_congr rfl hrow, sum_const, hS.card_eq, nsmul_eq_mul] at h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  nlinarith

include hG in
/-- `√Δ ≤ λ₀`. -/
theorem sqrt_maxDegree_le (hpos : 0 < n) :
    √(G.maxDegree : ℝ) ≤ hG.eigenvalues hn ⟨0, hpos⟩ := by
  set l0 := hG.eigenvalues hn ⟨0, hpos⟩
  have habs : ∀ j, |hG.eigenvalues hn j| ≤ l0 := fun j =>
    PerronFrobeniusSymm.abs_eigenvalue_le hn hG (PerronFrobeniusSymm.adjMatrix_nonneg G) hpos j
  have hl0 : 0 ≤ l0 := (abs_nonneg _).trans (habs ⟨0, hpos⟩)
  have hne : Nonempty V := by
    rw [← Fintype.card_pos_iff, ← finrank_euclideanSpace (𝕜 := ℝ), hn]; exact hpos
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have h := RichardsonIteration.norm_apply_le hn hG hl0 habs (EuclideanSpace.basisFun V ℝ v)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [GraphSpectrumBounds.norm_sq_basis, mul_pow,
    (EuclideanSpace.basisFun V ℝ).orthonormal.1 v, one_pow, mul_one, ← hv] at h2
  exact Real.sqrt_le_iff.2 ⟨hl0, h2⟩

end SpectralRadiusSubgraph
