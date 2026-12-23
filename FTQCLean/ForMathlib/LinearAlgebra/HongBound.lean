/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.StanleyBound

/-!
# Hong's bound on the spectral radius

**Theorem** (`hong`; Hong 1988). If a graph on `N` vertices with `m` edges has no isolated
vertices, every adjacency eigenvalue satisfies `λ² ≤ 2 m - N + 1`.

**Proof.** Let `f` be a unit eigenvector, `λ f(v) = ∑_{u ∼ v} f(u)`. By Cauchy–Schwarz,
`λ² = ∑_v (∑_{u ∼ v} f(u))² ≤ ∑_v d(v) ∑_{u ∼ v} f(u)² = ∑_u f(u)² ∑_{v ∼ u} d(v)`.
For each `u`, the degrees of the non-neighbours `w ≠ u` are at least `1`, so
`∑_{v ∼ u} d(v) = 2 m - d(u) - ∑_{w ≁ u, w ≠ u} d(w) ≤ 2 m - d(u) - (N - 1 - d(u))`.

## References

* Y. Hong, *A bound on the spectral radius of graphs*, Linear Algebra Appl. 108 (1988).
-/

open Module Finset Matrix

namespace HongBound

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma sum_swap (F : V → V → ℝ) :
    ∑ v, ∑ u ∈ G.neighborFinset v, F v u = ∑ u, ∑ v ∈ G.neighborFinset u, F v u := by
  classical
  simp only [G.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => if_congr (G.adj_comm v u) rfl rfl

/-- The degrees of the neighbours of `u` sum to at most `2 m - N + 1`. -/
lemma sum_degree_neighbors_le (hdeg : ∀ v, 0 < G.degree v) (u : V) :
    ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ) ≤ 2 * #G.edgeFinset - Fintype.card V + 1 := by
  classical
  have hu : u ∉ G.neighborFinset u := by simp
  set rest := univ \ insert u (G.neighborFinset u)
  have htot : ∑ v ∈ rest, (G.degree v : ℝ) + ∑ v ∈ insert u (G.neighborFinset u),
      (G.degree v : ℝ) = 2 * #G.edgeFinset := by
    rw [sum_sdiff (subset_univ _)]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [sum_insert hu] at htot
  have hcard : #rest + #(insert u (G.neighborFinset u)) = Fintype.card V :=
    card_sdiff_add_card_eq_card (subset_univ _)
  rw [card_insert_of_notMem hu, G.card_neighborFinset_eq_degree] at hcard
  have hrest : (#rest : ℝ) ≤ ∑ v ∈ rest, (G.degree v : ℝ) := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    exact sum_le_sum fun v _ => by exact_mod_cast hdeg v
  have hcard' : (#rest : ℝ) + (G.degree u + 1) = Fintype.card V := by exact_mod_cast hcard
  linarith

/-- The combinatorial core: a unit eigenvector of eigenvalue `λ` forces `λ² ≤ 2 m - N + 1`. -/
theorem sq_le_of_eigen (hdeg : ∀ v, 0 < G.degree v) (f : V → ℝ) (lam : ℝ)
    (hf : ∑ v, f v ^ 2 = 1) (hev : ∀ v, lam * f v = ∑ u ∈ G.neighborFinset v, f u) :
    lam ^ 2 ≤ 2 * #G.edgeFinset - Fintype.card V + 1 := by
  calc lam ^ 2 = ∑ v, (lam * f v) ^ 2 := by
        simp_rw [mul_pow]; rw [← mul_sum, hf, mul_one]
    _ ≤ ∑ v, ∑ u ∈ G.neighborFinset v, (G.degree v : ℝ) * f u ^ 2 :=
        sum_le_sum fun v _ => by
          rw [hev, ← mul_sum, ← G.card_neighborFinset_eq_degree]
          exact sq_sum_le_card_mul_sum_sq
    _ = ∑ u, f u ^ 2 * ∑ v ∈ G.neighborFinset u, (G.degree v : ℝ) := by
        rw [sum_swap G fun v u => (G.degree v : ℝ) * f u ^ 2]
        exact sum_congr rfl fun u _ => by rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
    _ ≤ ∑ u, f u ^ 2 * (2 * #G.edgeFinset - Fintype.card V + 1) :=
        sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (sum_degree_neighbors_le G hdeg u) (sq_nonneg _)
    _ = _ := by rw [← sum_mul, hf, one_mul]

variable [DecidableEq V] {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hG : (G.adjMatrix ℝ).toEuclideanLin.IsSymmetric)

/-- **Hong's bound**: without isolated vertices, `λ² ≤ 2 m - N + 1` for every eigenvalue. -/
theorem hong (hdeg : ∀ v, 0 < G.degree v) (j : Fin n) :
    hG.eigenvalues hn j ^ 2 ≤ 2 * #G.edgeFinset - Fintype.card V + 1 := by
  refine sq_le_of_eigen G hdeg (fun v => hG.eigenvectorBasis hn j v) _ ?_ fun v => ?_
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

end HongBound
