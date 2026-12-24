/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.CoherenceNSP
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Chebyshev

/-!
# The Welch bound on mutual coherence

Let `A : Matrix m n ℝ` have `n` unit-norm columns in `ℝ^m`, with Gram matrix `G = AᵀA`.

* `sum_sq_gram_eq`: `‖AᵀA‖_F² = ‖AAᵀ‖_F²`;
* `sum_sq_gram_ge`: `‖AᵀA‖_F² ≥ n² / m` (Cauchy–Schwarz on the diagonal of `AAᵀ`, whose
  trace is `n`);
* `welch` (**Welch bound**): if `|⟨a_j, a_k⟩| ≤ μ` for `j ≠ k` and `n > 1`, then
  `μ² ≥ (n - m) / (m (n - 1))`.

So for `n ≫ m` the coherence is at least about `1/√m`, and the coherence criterion
`NullSpaceProperty.nsp_of_coherence` certifies recovery of sparsity only `s ≈ √m / 2`;
equality holds exactly for equiangular tight frames.

## References

* L. Welch, *Lower bounds on the maximum cross correlation of signals*, IEEE Trans. Inform.
  Theory 20 (1974).
* S. Foucart, H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Thm. 5.7.
-/

open Finset Matrix

namespace NullSpaceProperty

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem gram_eq (A : Matrix m n ℝ) (j k : n) : gram A j k = (Aᵀ * A) j k := by
  simp [gram, Matrix.mul_apply]

omit [DecidableEq n] in
/-- `‖AᵀA‖_F² = ‖AAᵀ‖_F²`. -/
theorem sum_sq_gram_eq (A : Matrix m n ℝ) :
    ∑ j, ∑ k, gram A j k ^ 2 = ∑ i, ∑ i', ((A * Aᵀ) i i') ^ 2 := by
  have h1 : ∑ j, ∑ k, gram A j k ^ 2 = trace ((Aᵀ * A) * (Aᵀ * A)) := by
    simp only [trace, Matrix.diag, Matrix.mul_apply, gram_eq]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [sq]
    congr 1
    simp only [transpose_apply]
    exact sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, ∑ i', ((A * Aᵀ) i i') ^ 2 = trace ((A * Aᵀ) * (A * Aᵀ)) := by
    simp only [trace, Matrix.diag]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun i' _ => ?_
    rw [sq]
    congr 1
    simp only [Matrix.mul_apply, transpose_apply]
    exact sum_congr rfl fun j _ => by ring
  rw [h1, h2, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]

omit [DecidableEq n] in
theorem sum_sq_gram_ge (A : Matrix m n ℝ) (hdiag : ∀ j, gram A j j = 1) :
    (Fintype.card n : ℝ) ^ 2 ≤ Fintype.card m * ∑ j, ∑ k, gram A j k ^ 2 := by
  rw [sum_sq_gram_eq]
  have htr : ∑ i, (A * Aᵀ) i i = (Fintype.card n : ℝ) := by
    have : ∑ i, (A * Aᵀ) i i = ∑ j, gram A j j := by
      simp only [Matrix.mul_apply, transpose_apply, gram]
      rw [sum_comm]
    rw [this]; simp [hdiag]
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => (A * Aᵀ) i i)
  rw [htr, card_univ] at hcs
  calc _ ≤ (Fintype.card m : ℝ) * ∑ i, ((A * Aᵀ) i i) ^ 2 := by exact_mod_cast hcs
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
        exact single_le_sum (f := fun i' => ((A * Aᵀ) i i') ^ 2) (fun _ _ => sq_nonneg _)
          (mem_univ i)

omit [DecidableEq n] in
/-- **The Welch bound**. -/
theorem welch (A : Matrix m n ℝ) (hdiag : ∀ j, gram A j j = 1) {μ : ℝ}
    (hcoh : ∀ j k, j ≠ k → |gram A j k| ≤ μ) (hn : 1 < Fintype.card n) :
    ((Fintype.card n : ℝ) - Fintype.card m) /
      ((Fintype.card m : ℝ) * ((Fintype.card n : ℝ) - 1)) ≤ μ ^ 2 := by
  classical
  set N : ℝ := (Fintype.card n : ℝ) with hNd
  set M : ℝ := (Fintype.card m : ℝ) with hMd
  have hN1 : (1 : ℝ) < N := by rw [hNd]; exact_mod_cast hn
  have hM : 0 < M := by
    have : 0 < Fintype.card m := by
      by_contra h0
      push Not at h0
      have hm0 : Fintype.card m = 0 := by omega
      have := sum_sq_gram_ge A hdiag
      rw [hm0, Nat.cast_zero, zero_mul] at this
      have hpos : (0 : ℝ) < (Fintype.card n : ℝ) ^ 2 := by
        have : (0 : ℝ) < Fintype.card n := by exact_mod_cast (show 0 < Fintype.card n by omega)
        positivity
      linarith
    rw [hMd]; exact_mod_cast this
  have h1 := sum_sq_gram_ge A hdiag
  -- split diagonal and off-diagonal
  have hsplit : ∑ j, ∑ k, gram A j k ^ 2 = N + ∑ j, ∑ k ∈ univ.erase j, gram A j k ^ 2 := by
    have : ∀ j, ∑ k, gram A j k ^ 2 = 1 + ∑ k ∈ univ.erase j, gram A j k ^ 2 := by
      intro j; rw [← add_sum_erase _ _ (mem_univ j), hdiag]; norm_num
    rw [sum_congr rfl fun j _ => this j, sum_add_distrib]
    simp [N]
  have hoff : ∑ j, ∑ k ∈ univ.erase j, gram A j k ^ 2 ≤ N * ((N - 1) * μ ^ 2) := by
    calc _ ≤ ∑ _j : n, ∑ _k ∈ univ.erase _j, μ ^ 2 := by
          refine sum_le_sum fun j _ => sum_le_sum fun k hk => ?_
          have := hcoh j k (Ne.symm (ne_of_mem_erase hk))
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = N * ((N - 1) * μ ^ 2) := by
          simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
          rw [Nat.cast_sub (by omega)]
          simp [N]
  rw [div_le_iff₀ (by nlinarith)]
  have : N ^ 2 ≤ M * (N + N * ((N - 1) * μ ^ 2)) := by
    calc N ^ 2 ≤ M * ∑ j, ∑ k, gram A j k ^ 2 := h1
      _ ≤ _ := by rw [hsplit]; exact mul_le_mul_of_nonneg_left (by linarith) hM.le
  have hN0 : 0 < N := by linarith
  nlinarith

end NullSpaceProperty
