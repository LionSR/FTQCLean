/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.LaplacianConnectivity
import FTQCLean.ForMathlib.LinearAlgebra.VonNeumannTrace

/-!
# Trace identities for the Laplacian spectrum

For a graph with `N` vertices, `m` edges, degrees `d(v)` and Laplacian eigenvalues
`μ₀ ≥ ⋯ ≥ μ_{N-1} = 0`:

* `sum_eigenvalues`: `∑ μⱼ = 2 m` (the trace of `L`);
* `sum_sq_eigenvalues`: `∑ μⱼ² = ∑ d(v)² + 2 m` (the trace of `L²`, since
  `‖L e_v‖² = d(v)² + d(v)`);
* `two_mul_card_edges_le`: `2 m ≤ (N - 1) μ₀`, because `μ_{N-1} = 0`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer (2012), §1.3.
-/

open RCLike Module Finset Matrix

namespace LaplacianTrace

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hL : (G.lapMatrix ℝ).toEuclideanLin.IsSymmetric)

lemma lap_sq_apply (i j : V) :
    G.lapMatrix ℝ j i ^ 2 = (if j = i then (G.degree i : ℝ) ^ 2 else 0) +
      (if G.Adj i j then 1 else 0) := by
  by_cases h : j = i
  · subst h; simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
  · rw [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply, diagonal_apply_ne _ h,
      SimpleGraph.adjMatrix_apply]
    by_cases ha : G.Adj i j
    · have hb : G.Adj j i := ha.symm
      simp [h, ha, hb]
    · have hb : ¬G.Adj j i := fun hji => ha hji.symm
      simp [h, ha, hb]

lemma norm_sq_basis (i : V) :
    ‖(G.lapMatrix ℝ).toEuclideanLin (EuclideanSpace.basisFun V ℝ i)‖ ^ 2 =
      (G.degree i : ℝ) ^ 2 + G.degree i := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [EuclideanSpace.basisFun_apply, ofLp_toLpLin, PiLp.ofLp_single, toLin'_apply',
    mulVecLin_apply,
    mulVec_single, MulOpposite.op_one, Pi.smul_apply, col_apply, one_smul, Real.norm_eq_abs,
    sq_abs]
  simp_rw [lap_sq_apply]
  rw [sum_add_distrib, sum_ite_eq' univ i, ite_eq_left (mem_univ _),
    G.degree_eq_sum_if_adj (R := ℝ)]

include hL in
/-- `∑ μⱼ = 2 m`. -/
theorem sum_eigenvalues : ∑ j, hL.eigenvalues hn j = 2 * #G.edgeFinset := by
  rw [← SchurMajorization.sum_diag_eq hn hL (EuclideanSpace.basisFun V ℝ)]
  simp only [re_to_real, EuclideanSpace.basisFun_apply, LaplacianSpectrum.inner_single]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

include hL in
/-- `∑ μⱼ² = ∑ d(v)² + 2 m`. -/
theorem sum_sq_eigenvalues :
    ∑ j, hL.eigenvalues hn j ^ 2 = ∑ v, (G.degree v : ℝ) ^ 2 + 2 * #G.edgeFinset := by
  rw [← VonNeumannTrace.re_trace_comp_self hn hL,
    VonNeumannTrace.re_trace_comp_self_eq_sum_norm_sq hL (EuclideanSpace.basisFun V ℝ)]
  simp only [norm_sq_basis, sum_add_distrib]
  congr 1
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

include hL in
/-- `2 m ≤ (N - 1) μ₀`. -/
theorem two_mul_card_edges_le (hpos : 0 < n) :
    2 * (#G.edgeFinset : ℝ) ≤ (n - 1) * hL.eigenvalues hn ⟨0, hpos⟩ := by
  have hne : Nonempty V := by
    rw [← Fintype.card_pos_iff, ← finrank_euclideanSpace (𝕜 := ℝ), hn]; exact hpos
  set z : Fin n := ⟨n - 1, by omega⟩
  have h0 := LaplacianConnectivity.eigenvalue_last_eq_zero G hn hL hpos
  rw [← sum_eigenvalues G hn hL, ← add_sum_erase _ _ (mem_univ z), h0, zero_add]
  have : ∑ j ∈ univ.erase z, hL.eigenvalues hn j ≤ ∑ _j ∈ univ.erase z,
      hL.eigenvalues hn ⟨0, hpos⟩ :=
    sum_le_sum fun j _ => hL.eigenvalues_antitone hn (show (⟨0, hpos⟩ : Fin n) ≤ j from
      Nat.zero_le _)
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (by omega), Nat.cast_one] at this
  exact this

end LaplacianTrace
