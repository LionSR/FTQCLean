/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.CourantFischer

/-!
# Ky Fan's maximum principle

Let `T` be self-adjoint on an `n`-dimensional inner product space, with eigenvalues
`λ₀ ≥ ⋯ ≥ λ_{n-1}`.  For every orthonormal family `u₁, …, u_k`,

`∑ᵢ re ⟪T uᵢ, uᵢ⟫ ≤ λ₀ + ⋯ + λ_{k-1}`  (`sum_le`),

with equality for the top `k` eigenvectors (`sum_eigenvectors`).  So the sum of the `k`
largest eigenvalues is the maximum of `tr(P T)` over rank-`k` orthogonal projections `P`.  It
is a convex function of `T`.

The proof expands `re ⟪T uᵢ, uᵢ⟫ = ∑ⱼ λⱼ |⟪bⱼ, uᵢ⟫|²` in the eigenbasis.  The weights
`wⱼ = ∑ᵢ |⟪bⱼ, uᵢ⟫|²` lie in `[0, 1]` (Bessel) and sum to `k` (Parseval).  The **bathtub
lemma** (`bathtub`) says that such weights put on decreasing values give at most the sum of the
`k` largest values.
-/

open RCLike Module Finset CourantFischer

namespace KyFan

lemma card_filter_lt {n k : ℕ} (hk : k ≤ n) :
    #(univ.filter fun j : Fin n => (j : ℕ) < k) = k := by
  have : (univ.filter fun j : Fin n => (j : ℕ) < k).map Fin.valEmbedding = range k := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← card_map, this, card_range]

/-- **The bathtub lemma.**  Weights in `[0, 1]` with total mass `k`, placed on a decreasing
sequence, give at most the sum of its first `k` terms. -/
theorem bathtub {n : ℕ} (lam w : Fin n → ℝ) (hlam : Antitone lam) (hw0 : ∀ j, 0 ≤ w j)
    (hw1 : ∀ j, w j ≤ 1) (k : ℕ) (hsum : ∑ j, w j = k) :
    ∑ j, lam j * w j ≤ ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < k), lam j := by
  have hkn : k ≤ n := by
    have : ∑ j, w j ≤ ∑ _j : Fin n, (1 : ℝ) := sum_le_sum fun j _ => hw1 j
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hsum] at this
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hw : ∀ j, w j = 0 := fun j =>
      (sum_eq_zero_iff_of_nonneg fun j _ => hw0 j).1 (by simpa using hsum) j (mem_univ j)
    simp [hw]
  set A := univ.filter (fun j : Fin n => (j : ℕ) < k)
  set μ := lam ⟨k - 1, by omega⟩
  have hA : ∀ j ∈ A, μ ≤ lam j := fun j hj =>
    hlam (show j ≤ ⟨k - 1, by omega⟩ from Fin.le_def.2 (by simp [A] at hj; simp; omega))
  have hAc : ∀ j ∈ univ.filter (fun j : Fin n => ¬ (j : ℕ) < k), lam j ≤ μ := fun j hj =>
    hlam (show (⟨k - 1, by omega⟩ : Fin n) ≤ j from Fin.le_def.2 (by simp at hj; simp; omega))
  have hsplit : ∑ j, lam j * w j = ∑ j ∈ A, lam j * w j +
      ∑ j ∈ univ.filter (fun j : Fin n => ¬ (j : ℕ) < k), lam j * w j :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hwsplit : ∑ j, w j = ∑ j ∈ A, w j +
      ∑ j ∈ univ.filter (fun j : Fin n => ¬ (j : ℕ) < k), w j :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have h1 : ∑ j ∈ A, μ * (1 - w j) ≤ ∑ j ∈ A, lam j * (1 - w j) :=
    sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hA j hj) (by linarith [hw1 j])
  have h2 : ∑ j ∈ univ.filter (fun j : Fin n => ¬ (j : ℕ) < k), lam j * w j ≤
      ∑ j ∈ univ.filter (fun j : Fin n => ¬ (j : ℕ) < k), μ * w j :=
    sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hAc j hj) (hw0 j)
  have hcard : (#A : ℝ) = k := by exact_mod_cast card_filter_lt hkn
  simp only [mul_sub, mul_one, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h1
  rw [← mul_sum] at h2
  rw [hcard] at h1
  have hμ : (k : ℝ) * μ - μ * ∑ j ∈ A, w j =
      μ * ∑ j ∈ univ.filter (fun j : Fin n => ¬ (j : ℕ) < k), w j := by
    rw [← hsum, hwsplit]; ring
  rw [hsplit]
  linarith

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n) {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)

/-- **Ky Fan's inequality.**  For any orthonormal family `u` of size `k`,
`∑ᵢ re ⟪T uᵢ, uᵢ⟫ ≤ λ₀ + ⋯ + λ_{k-1}`. -/
theorem sum_le {ι : Type*} [Fintype ι] (u : ι → E) (hu : Orthonormal 𝕜 u) :
    ∑ i, re (inner 𝕜 (T (u i)) (u i)) ≤
      ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < Fintype.card ι), hT.eigenvalues hn j := by
  set b := hT.eigenvectorBasis hn
  set w : Fin n → ℝ := fun j => ∑ i, ‖coord hn hT (u i) j‖ ^ 2
  have hexp : ∑ i, re (inner 𝕜 (T (u i)) (u i)) = ∑ j, hT.eigenvalues hn j * w j := by
    simp only [re_inner_eq hn hT, w, mul_sum]
    exact sum_comm
  rw [hexp]
  apply bathtub _ w (hT.eigenvalues_antitone hn)
  · exact fun j => sum_nonneg fun i _ => by positivity
  · intro j
    have := hu.sum_inner_products_le (b j) (s := univ)
    rw [b.orthonormal.1 j, one_pow] at this
    refine le_trans (le_of_eq ?_) this
    refine sum_congr rfl fun i _ => ?_
    rw [coord, OrthonormalBasis.repr_apply_apply, norm_inner_symm]
  · simp only [w]
    rw [sum_comm]
    simp only [← norm_sq_eq hn hT, hu.1, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one]

/-- The top `k` eigenvectors attain Ky Fan's bound. -/
theorem sum_eigenvectors (k : ℕ) :
    ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < k),
      re (inner 𝕜 (T (hT.eigenvectorBasis hn j)) (hT.eigenvectorBasis hn j)) =
      ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < k), hT.eigenvalues hn j := by
  refine sum_congr rfl fun j _ => ?_
  rw [hT.apply_eigenvectorBasis, inner_smul_left, conj_ofReal, inner_self_eq_norm_sq_to_K,
    (hT.eigenvectorBasis hn).orthonormal.1 j]
  simp

end KyFan
