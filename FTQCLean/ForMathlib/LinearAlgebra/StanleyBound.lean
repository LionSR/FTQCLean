/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stanley's bound on the spectral radius

**Theorem** (`stanley`; Stanley 1987). A graph with `m` edges has largest adjacency eigenvalue
`λ₀ ≤ (-1 + √(1 + 8 m)) / 2`. In fact every adjacency eigenvalue satisfies `λ² + λ ≤ 2 m`
(`sq_add_le`).

**Proof.** Let `f` be a unit eigenvector, `λ f(v) = ∑_{u ∼ v} f(u)`. By Cauchy–Schwarz and since
`v ≁ v`, `λ² f(v)² ≤ d(v) ∑_{u ∼ v} f(u)² ≤ d(v) (1 - f(v)²)`; summing,
`λ² ≤ 2 m - ∑ d(v) f(v)²`. On the other hand
`λ = ∑_v ∑_{u ∼ v} f(v) f(u) ≤ ∑_v ∑_{u ∼ v} (f(v)² + f(u)²) / 2 = ∑ d(v) f(v)²`.

## References

* R. P. Stanley, *A bound on the spectral radius of graphs with `e` edges*, Linear Algebra Appl.
  87 (1987).
-/

open Module Finset Matrix

namespace StanleyBound

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma sum_neighbors (g : V → ℝ) :
    ∑ v, ∑ u ∈ G.neighborFinset v, g u = ∑ v, (G.degree v : ℝ) * g v := by
  have h : ∀ v, ∑ u ∈ G.neighborFinset v, g u = ∑ u, if G.Adj u v then g u else 0 := fun v => by
    rw [G.neighborFinset_eq_filter, sum_filter]
    exact sum_congr rfl fun u _ => if_congr (G.adj_comm v u) rfl rfl
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_filter, ← G.neighborFinset_eq_filter, sum_const, G.card_neighborFinset_eq_degree,
    nsmul_eq_mul]

/-- The combinatorial core: a unit eigenvector `f` of eigenvalue `λ` forces `λ² + λ ≤ 2 m`. -/
theorem sq_add_le_of_eigen (f : V → ℝ) (lam : ℝ) (hf : ∑ v, f v ^ 2 = 1)
    (hev : ∀ v, lam * f v = ∑ u ∈ G.neighborFinset v, f u) :
    lam ^ 2 + lam ≤ 2 * #G.edgeFinset := by
  classical
  have hdeg : (∑ v, (G.degree v : ℝ)) = 2 * #G.edgeFinset := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  -- first inequality
  have h1 : ∀ v, lam ^ 2 * f v ^ 2 ≤ G.degree v * (1 - f v ^ 2) := fun v => by
    have hcs := sq_sum_le_card_mul_sum_sq (s := G.neighborFinset v) (f := f)
    rw [G.card_neighborFinset_eq_degree, ← hev] at hcs
    have hsub : ∑ u ∈ G.neighborFinset v, f u ^ 2 ≤ ∑ u ∈ univ.erase v, f u ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (fun u hu => by
          rw [SimpleGraph.mem_neighborFinset] at hu
          exact mem_erase.2 ⟨fun h => G.irrefl (h ▸ hu), mem_univ _⟩)
        fun _ _ _ => sq_nonneg _
    have hrest : ∑ u ∈ univ.erase v, f u ^ 2 = 1 - f v ^ 2 := by
      rw [← hf, ← add_sum_erase _ _ (mem_univ v)]; ring
    rw [hrest] at hsub
    have := mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg (G.degree v) : (0 : ℝ) ≤ G.degree v)
    nlinarith
  have hA : lam ^ 2 ≤ 2 * #G.edgeFinset - ∑ v, (G.degree v : ℝ) * f v ^ 2 := by
    have := sum_le_sum fun v (_ : v ∈ univ) => h1 v
    rw [← mul_sum, hf, mul_one] at this
    simp only [mul_sub, mul_one, sum_sub_distrib, hdeg] at this
    exact this
  -- second inequality
  have hB : lam ≤ ∑ v, (G.degree v : ℝ) * f v ^ 2 := by
    have e : lam = ∑ v, ∑ u ∈ G.neighborFinset v, f v * f u := by
      calc lam = lam * ∑ v, f v ^ 2 := by rw [hf, mul_one]
        _ = ∑ v, f v * (lam * f v) := by
              rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
        _ = _ := sum_congr rfl fun v _ => by rw [hev, mul_sum]
    have hle : ∑ v, ∑ u ∈ G.neighborFinset v, f v * f u ≤
        ∑ v, ∑ u ∈ G.neighborFinset v, (f v ^ 2 + f u ^ 2) / 2 :=
      sum_le_sum fun v _ => sum_le_sum fun u _ => by nlinarith [sq_nonneg (f v - f u)]
    have hsplit : ∑ v, ∑ u ∈ G.neighborFinset v, (f v ^ 2 + f u ^ 2) / 2 =
        (∑ v, (G.degree v : ℝ) * f v ^ 2 + ∑ v, ∑ u ∈ G.neighborFinset v, f u ^ 2) / 2 := by
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_div, sum_add_distrib, sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    rw [hsplit, sum_neighbors G fun u => f u ^ 2] at hle
    linarith
  linarith

variable [DecidableEq V] {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hG : (G.adjMatrix ℝ).toEuclideanLin.IsSymmetric)

/-- Every adjacency eigenvalue satisfies `λ² + λ ≤ 2 m`. -/
theorem sq_add_le (j : Fin n) :
    hG.eigenvalues hn j ^ 2 + hG.eigenvalues hn j ≤ 2 * #G.edgeFinset := by
  refine sq_add_le_of_eigen G (fun v => hG.eigenvectorBasis hn j v) _ ?_ fun v => ?_
  · have h : ‖hG.eigenvectorBasis hn j‖ ^ 2 = 1 := by
      rw [(hG.eigenvectorBasis hn).orthonormal.1 j, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa using h
  · have h := congrArg (fun x : EuclideanSpace ℝ V => x v) (hG.apply_eigenvectorBasis hn j)
    simp only [PiLp.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq] at h
    have h2 : ((G.adjMatrix ℝ).toEuclideanLin (hG.eigenvectorBasis hn j)).ofLp v =
        ∑ u ∈ G.neighborFinset v, (hG.eigenvectorBasis hn j).ofLp u := by
      simp only [ofLp_toLpLin, toLin'_apply', mulVecLin_apply, SimpleGraph.adjMatrix_mulVec_apply]
    exact h.symm.trans h2

/-- **Stanley's bound**: `λ₀ ≤ (-1 + √(1 + 8 m)) / 2`. -/
theorem stanley (j : Fin n) :
    hG.eigenvalues hn j ≤ (-1 + √(1 + 8 * #G.edgeFinset)) / 2 := by
  have h := sq_add_le G hn hG j
  have h2 : |2 * hG.eigenvalues hn j + 1| ≤ √(1 + 8 * #G.edgeFinset) :=
    Real.abs_le_sqrt (by nlinarith)
  linarith [le_abs_self (2 * hG.eigenvalues hn j + 1)]

end StanleyBound
