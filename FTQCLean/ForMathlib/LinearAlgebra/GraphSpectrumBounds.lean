/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.VonNeumannTrace
import FTQCLean.ForMathlib.LinearAlgebra.PerronFrobeniusSymm

/-!
# Trace bounds on adjacency eigenvalues

Let `G` be a simple graph on `n` vertices with `m` edges, and let `λ₀ ≥ ⋯ ≥ λ_{n-1}` be the
eigenvalues of its adjacency matrix.

* `sum_eigenvalues`: `∑ⱼ λⱼ = tr A = 0`;
* `sum_sq_eigenvalues`: `∑ⱼ λⱼ² = tr A² = 2m`;
* `eigenvalue_sq_le` (**Hong-type bound**): `n λ₀² ≤ 2m (n - 1)`, i.e.
  `λ_max ≤ √(2m (n-1)/n)`;
* `eigenvalue_last_le`: `(n - 1) λ_{n-1} ≤ -λ₀`, so the least eigenvalue is at most
  `-λ_max / (n - 1)`.

## References

* Y. Hong, *A bound on the spectral radius of graphs*, Linear Algebra Appl. 108 (1988).
* R. P. Stanley, *A bound on the spectral radius of graphs with e edges*, Linear Algebra Appl.
  87 (1987).
-/

open RCLike Module Finset CourantFischer Matrix

namespace GraphSpectrumBounds

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hG : (G.adjMatrix ℝ).toEuclideanLin.IsSymmetric)

lemma inner_basis (i : V) :
    inner ℝ ((G.adjMatrix ℝ).toEuclideanLin (EuclideanSpace.basisFun V ℝ i))
      (EuclideanSpace.basisFun V ℝ i) = 0 := by
  simp [EuclideanSpace.inner_single_right]

lemma norm_sq_basis (i : V) :
    ‖(G.adjMatrix ℝ).toEuclideanLin (EuclideanSpace.basisFun V ℝ i)‖ ^ 2 = G.degree i := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [EuclideanSpace.basisFun_apply]
  simp only [ofLp_toLpLin, PiLp.ofLp_single, toLin'_apply', mulVecLin_apply,
    SimpleGraph.adjMatrix_mulVec_apply,
    sum_pi_single', SimpleGraph.mem_neighborFinset, Real.norm_eq_abs, sq_abs, ite_pow, one_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_boole, Nat.cast_inj]
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  congr 2
  ext j
  simp [G.adj_comm]

include hG in
/-- The adjacency eigenvalues sum to zero. -/
theorem sum_eigenvalues : ∑ j, hG.eigenvalues hn j = 0 := by
  rw [← SchurMajorization.sum_diag_eq hn hG (EuclideanSpace.basisFun V ℝ)]
  simp only [re_to_real, inner_basis, sum_const_zero]

include hG in
/-- The squared adjacency eigenvalues sum to twice the number of edges. -/
theorem sum_sq_eigenvalues : ∑ j, hG.eigenvalues hn j ^ 2 = 2 * #G.edgeFinset := by
  rw [← VonNeumannTrace.re_trace_comp_self hn hG,
    VonNeumannTrace.re_trace_comp_self_eq_sum_norm_sq hG (EuclideanSpace.basisFun V ℝ)]
  simp only [norm_sq_basis]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

include hG in
/-- **Hong-type bound**: `n λ₀² ≤ 2 m (n - 1)`. -/
theorem eigenvalue_sq_le (hpos : 0 < n) :
    n * hG.eigenvalues hn ⟨0, hpos⟩ ^ 2 ≤ 2 * #G.edgeFinset * (n - 1) := by
  set l := hG.eigenvalues hn
  set z : Fin n := ⟨0, hpos⟩
  have hs := sum_eigenvalues G hn hG
  have hq := sum_sq_eigenvalues G hn hG
  rw [← add_sum_erase _ _ (mem_univ z)] at hs hq
  have hcs := sum_mul_sq_le_sq_mul_sq (univ.erase z) (fun _ => (1 : ℝ)) l
  simp only [one_mul, one_pow, sum_const, card_erase_of_mem (mem_univ z), card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hsum : ∑ j ∈ univ.erase z, l j = -l z := by linarith
  rw [hsum, neg_sq] at hcs
  have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hn1] at hcs
  nlinarith [hcs, hq]

include hG in
/-- The least eigenvalue is at most `-λ_max / (n - 1)`. -/
theorem eigenvalue_last_le (hpos : 0 < n) :
    ((n : ℝ) - 1) * hG.eigenvalues hn ⟨n - 1, by omega⟩ ≤ -hG.eigenvalues hn ⟨0, hpos⟩ := by
  set l := hG.eigenvalues hn
  set z : Fin n := ⟨0, hpos⟩
  have hs := sum_eigenvalues G hn hG
  rw [← add_sum_erase _ _ (mem_univ z)] at hs
  have hle : ∑ j ∈ univ.erase z, l ⟨n - 1, by omega⟩ ≤ ∑ j ∈ univ.erase z, l j :=
    sum_le_sum fun j _ => hG.eigenvalues_antitone hn
      (Fin.le_iff_val_le_val.2 (by have := j.2; simp only; omega))
  simp only [sum_const, card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hle
  have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hn1] at hle
  linarith

end GraphSpectrumBounds
