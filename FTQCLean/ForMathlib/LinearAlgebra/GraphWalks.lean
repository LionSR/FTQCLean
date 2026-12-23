/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.GraphSpectrumBounds
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Closed walks and adjacency eigenvalues

* `re_trace_pow` (any self-adjoint `T`): `re tr(Tᵏ) = ∑ⱼ λⱼᵏ`;
* `card_closedWalks_eq`: for a graph `G`, the number of closed walks of length `k`,
  `∑ᵥ #{walks v → v of length k}`, equals `∑ⱼ λⱼᵏ`, where `λⱼ` are the adjacency eigenvalues;
* `card_closedWalks_le`: for `k ≥ 2`, this number is at most `2 |E| λ_max^{k-2}`.

The last bound uses `|λⱼ| ≤ λ_max` (Perron–Frobenius) and `∑ⱼ λⱼ² = 2|E|`.  For `k = 3`, the
number of closed walks is six times the number of triangles, so a graph has at most
`|E| λ_max / 3` triangles.
-/

open RCLike Module Finset CourantFischer Matrix

namespace GraphWalks

section General

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n) {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)

lemma pow_apply_eigenvector (k : ℕ) (j : Fin n) :
    (T ^ k) (hT.eigenvectorBasis hn j) =
      ((hT.eigenvalues hn j : 𝕜) ^ k) • hT.eigenvectorBasis hn j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, hT.apply_eigenvectorBasis, smul_smul,
      pow_succ]

/-- `re tr(Tᵏ) = ∑ⱼ λⱼᵏ`. -/
theorem re_trace_pow (k : ℕ) : re (LinearMap.trace 𝕜 E (T ^ k)) = ∑ j, hT.eigenvalues hn j ^ k := by
  rw [LinearMap.trace_eq_sum_inner _ (hT.eigenvectorBasis hn), map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_apply_eigenvector, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (hT.eigenvectorBasis hn).orthonormal.1 j, ofReal_one, one_pow, mul_one, ← ofReal_pow,
    ofReal_re]

end General

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma toEuclideanLin_pow (A : Matrix V V ℝ) (k : ℕ) :
    (A ^ k).toEuclideanLin = A.toEuclideanLin ^ k := by
  induction k with
  | zero => ext x i; simp
  | succ k ih =>
    rw [pow_succ', pow_succ', ← ih]
    ext x i
    simp

lemma re_trace_toEuclideanLin (A : Matrix V V ℝ) :
    re (LinearMap.trace ℝ _ A.toEuclideanLin) = A.trace := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun V ℝ), map_sum, Matrix.trace]
  refine sum_congr rfl fun i _ => ?_
  simp [EuclideanSpace.inner_single_left]

variable (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
  (hn : finrank ℝ (EuclideanSpace ℝ V) = n) (hG : (G.adjMatrix ℝ).toEuclideanLin.IsSymmetric)

include hG in
/-- **Closed walks count**: `∑ᵥ #{closed walks at v of length k} = ∑ⱼ λⱼᵏ`. -/
theorem card_closedWalks_eq (k : ℕ) :
    (∑ v, (Fintype.card {p : G.Walk v v | p.length = k} : ℝ)) = ∑ j, hG.eigenvalues hn j ^ k := by
  rw [← re_trace_pow hn hG k, ← toEuclideanLin_pow, re_trace_toEuclideanLin, Matrix.trace]
  refine sum_congr rfl fun v _ => ?_
  rw [Matrix.diag_apply, SimpleGraph.adjMatrix_pow_apply_eq_card_walk]

include hG in
/-- For `k ≥ 2`, the number of closed walks of length `k` is at most `2 |E| λ_max^{k-2}`. -/
theorem card_closedWalks_le (hpos : 0 < n) {k : ℕ} (hk : 2 ≤ k) :
    (∑ v, (Fintype.card {p : G.Walk v v | p.length = k} : ℝ)) ≤
      2 * #G.edgeFinset * hG.eigenvalues hn ⟨0, hpos⟩ ^ (k - 2) := by
  rw [card_closedWalks_eq G hn hG k]
  set l0 := hG.eigenvalues hn ⟨0, hpos⟩
  have habs : ∀ j, |hG.eigenvalues hn j| ≤ l0 := fun j =>
    PerronFrobeniusSymm.abs_eigenvalue_le hn hG (PerronFrobeniusSymm.adjMatrix_nonneg G) hpos j
  calc ∑ j, hG.eigenvalues hn j ^ k ≤ ∑ j, l0 ^ (k - 2) * hG.eigenvalues hn j ^ 2 := by
        refine sum_le_sum fun j _ => ?_
        have hsplit : hG.eigenvalues hn j ^ k =
            hG.eigenvalues hn j ^ (k - 2) * hG.eigenvalues hn j ^ 2 := by
          rw [← pow_add]; congr 1; omega
        rw [hsplit]
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_pow, abs_pow, sq_abs]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (habs j) _)
          (sq_nonneg _)
    _ = l0 ^ (k - 2) * (2 * #G.edgeFinset) := by
        rw [← mul_sum, GraphSpectrumBounds.sum_sq_eigenvalues G hn hG]
    _ = 2 * #G.edgeFinset * l0 ^ (k - 2) := by ring

end GraphWalks
