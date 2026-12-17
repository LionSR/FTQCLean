/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.KyFan

/-!
# Schur's majorization theorem

Let `T` be self-adjoint on an `n`-dimensional inner product space, with eigenvalues
`λ₀ ≥ ⋯ ≥ λ_{n-1}`, and let `e` be any orthonormal basis.  The "diagonal entries"
`dᵢ = re ⟪T eᵢ, eᵢ⟫` are majorized by the eigenvalues (Schur 1923).  This is the easy half of
the Schur–Horn theorem.

* `sum_diag_eq`: `∑ᵢ dᵢ = ∑ⱼ λⱼ` (the trace);
* `sum_diag_le`: for any `k` of the indices, `∑_{i ∈ S} dᵢ ≤ λ₀ + ⋯ + λ_{k-1}`;
* `le_sum_diag`: and `∑_{i ∈ S} dᵢ ≥ λ_{n-k} + ⋯ + λ_{n-1}`.

In particular every diagonal entry lies in `[λ_{n-1}, λ₀]`.
-/

open RCLike Module Finset CourantFischer

namespace SchurMajorization

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n) {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)
  {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι 𝕜 E)

/-- **Trace identity**: the diagonal entries sum to the sum of the eigenvalues. -/
theorem sum_diag_eq : ∑ i, re (inner 𝕜 (T (e i)) (e i)) = ∑ j, hT.eigenvalues hn j := by
  simp only [re_inner_eq hn hT]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  have h1 : ∑ i, ‖coord hn hT (e i) j‖ ^ 2 = ‖hT.eigenvectorBasis hn j‖ ^ 2 := by
    rw [← e.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun i _ => ?_
    rw [coord, OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
      norm_inner_symm]
  rw [h1, (hT.eigenvectorBasis hn).orthonormal.1 j, one_pow, mul_one]

/-- **Upper majorization**: any `k` diagonal entries sum to at most the `k` largest
eigenvalues. -/
theorem sum_diag_le (S : Finset ι) :
    ∑ i ∈ S, re (inner 𝕜 (T (e i)) (e i)) ≤
      ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < S.card), hT.eigenvalues hn j := by
  have hu : Orthonormal 𝕜 (fun i : S => e i) :=
    e.orthonormal.comp _ Subtype.val_injective
  have := KyFan.sum_le hn hT (fun i : S => e i) hu
  rw [Fintype.card_coe] at this
  rwa [← sum_coe_sort S]

/-- **Lower majorization**: any `k` diagonal entries sum to at least the `k` smallest
eigenvalues. -/
theorem le_sum_diag (S : Finset ι) :
    ∑ j ∈ univ.filter (fun j : Fin n => ¬ (j : ℕ) < n - S.card), hT.eigenvalues hn j ≤
      ∑ i ∈ S, re (inner 𝕜 (T (e i)) (e i)) := by
  classical
  have hcard : Fintype.card ι = n := by
    rw [← hn, finrank_eq_card_basis e.toBasis]
  have hc := sum_diag_le hn hT e Sᶜ
  rw [card_compl, hcard] at hc
  have htot := sum_diag_eq hn hT e
  rw [← sum_add_sum_compl S] at htot
  rw [← sum_filter_add_sum_filter_not univ (fun j : Fin n => (j : ℕ) < n - S.card)] at htot
  linarith

omit [Fintype ι] in
/-- `λ_min ‖x‖² ≤ re ⟪T x, x⟫` for every `x`. -/
theorem min_le (hpos : 0 < n) (x : E) :
    hT.eigenvalues hn ⟨n - 1, by omega⟩ * ‖x‖ ^ 2 ≤ re (inner 𝕜 (T x) x) := by
  rw [re_inner_eq hn hT, norm_sq_eq hn hT, mul_sum]
  refine sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_right
    (hT.eigenvalues_antitone hn (show j ≤ (⟨n - 1, by omega⟩ : Fin n) from
      Fin.le_def.2 (by simp; omega))) (by positivity)

/-- Every diagonal entry lies between the extreme eigenvalues. -/
theorem diag_mem (hpos : 0 < n) (i : ι) :
    hT.eigenvalues hn ⟨n - 1, by omega⟩ ≤ re (inner 𝕜 (T (e i)) (e i)) ∧
      re (inner 𝕜 (T (e i)) (e i)) ≤ hT.eigenvalues hn ⟨0, hpos⟩ := by
  constructor
  · have := min_le hn hT hpos (e i)
    rwa [e.orthonormal.1 i, one_pow, mul_one] at this
  · have := le_max hn hpos hT (e i)
    rwa [e.orthonormal.1 i, one_pow, mul_one] at this

end SchurMajorization
