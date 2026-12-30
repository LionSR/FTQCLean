/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Channel.Capacity

/-!
# Optimizing a transition between two channel inputs

We prove the finite variational formula of Goel (Hexagon 2612.01781v1,
Section 2.1). The two matrices U,V give
the output amplitudes of the two inputs in a common dilation. The receiver
basis diagonalizes the state of the first input. We include zero eigenvalues.
-/

open Matrix
open scoped ComplexConjugate

namespace Reliability.SignalRatio

noncomputable section

variable {ι E : Type*} [Fintype ι] [Fintype E]

/-- The diagonal of the state of the receiver. -/
def base (U : Matrix ι E ℂ) (i : ι) : ℝ := ∑ e, Complex.normSq (U i e)

/-- An entry of the optimized expression. -/
def entry (p : ι → ℝ) (C : Matrix ι ι ℂ) (ij : ι × ι) : ℝ :=
  Complex.normSq (C ij.1 ij.2) / (p ij.1 + p ij.2)

/-- The transition ratio, using the zero convention for zero denominators. -/
def ratio (p : ι → ℝ) (C : Matrix ι ι ℂ) : ℝ := ∑ ij, entry p C ij

/-- A maximizing output matrix. -/
def optimal (p : ι → ℝ) (C : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun j i ↦ conj (C i j) / ((p i + p j : ℝ) : ℂ)

/-- The sum of the second moments in both orders of multiplication. -/
def cost (ρ Z : Matrix ι ι ℂ) : ℝ := (ρ * (Z * Zᴴ + Zᴴ * Z)).trace.re

omit [Fintype ι] in
theorem base_nonneg (U : Matrix ι E ℂ) (i : ι) : 0 ≤ base U i :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

omit [Fintype ι] in
theorem vanishes (U V : Matrix ι E ℂ) {i j : ι} (h : base U i + base U j = 0) :
    (V * Uᴴ) i j = 0 := by
  have hj : base U j = 0 := by linarith [base_nonneg U i, base_nonneg U j]
  have he (e : E) : U j e = 0 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg
      (f := fun a ↦ Complex.normSq (U j a)) (fun _ _ ↦ Complex.normSq_nonneg _)).mp hj e
        (Finset.mem_univ _)
    exact Complex.normSq_eq_zero.mp hh
  simp [Matrix.mul_apply, he]

private theorem pairing (C Z : Matrix ι ι ℂ) :
    (Z * C).trace = ∑ t : ι × ι, Z t.2 t.1 * C t.1 t.2 := by
  simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

theorem optimal_trace (p : ι → ℝ) (C : Matrix ι ι ℂ) :
    (optimal p C * C).trace = (ratio p C : ℂ) := by
  simp only [pairing, optimal, of_apply, ratio, entry, Complex.ofReal_sum,
    Complex.ofReal_div, Complex.normSq_eq_conj_mul_self, div_mul_eq_mul_div]

variable [DecidableEq ι]

theorem cost_diagonal (p : ι → ℝ) (Z : Matrix ι ι ℂ) :
    cost (diagonal fun i ↦ (p i : ℂ)) Z =
      ∑ t : ι × ι, (p t.1 + p t.2) * Complex.normSq (Z t.2 t.1) := by
  simp only [cost, trace, diag_apply, Matrix.diagonal_mul]
  simp only [Matrix.add_apply, Matrix.mul_apply,
    conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.mul_conj, Complex.re_sum,
    Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Fintype.sum_prod_type,
    add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j ↦ p i * Complex.normSq (Z i j)), add_comm]

theorem optimal_cost (p : ι → ℝ) (C : Matrix ι ι ℂ) :
    cost (diagonal fun i ↦ (p i : ℂ)) (optimal p C) = ratio p C := by
  rw [cost_diagonal]
  refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  simp only [optimal, of_apply, entry, Complex.normSq_div,
    Complex.normSq_conj, Complex.normSq_ofReal]
  by_cases h : p i + p j = 0
  · simp [h]
  field_simp


/-- Weighted Cauchy--Schwarz, retaining the null space of the receiver. -/
theorem transition_bound (U V : Matrix ι E ℂ) (Z : Matrix ι ι ℂ)
    (hu : U * Uᴴ = diagonal fun i ↦ (base U i : ℂ)) :
    Complex.normSq (Z * (V * Uᴴ)).trace ≤ ratio (base U) (V * Uᴴ) * cost (U * Uᴴ) Z := by
  let C := V * Uᴴ
  rw [Complex.normSq_eq_norm_sq, pairing, hu, cost_diagonal]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (f := entry (base U) C)
  · exact fun _ _ ↦ div_nonneg (Complex.normSq_nonneg _)
      (add_nonneg (base_nonneg _ _) (base_nonneg _ _))
  · exact fun _ _ ↦ mul_nonneg (add_nonneg (base_nonneg _ _) (base_nonneg _ _))
      (Complex.normSq_nonneg _)
  · rintro ⟨i, j⟩ _
    simp only [entry, C, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq]
    by_cases h : base U i + base U j = 0
    · simp [vanishes U V h]
    apply le_of_eq
    field_simp

/-- A strict transition exists exactly at the strict spectral test, including
the degenerate cases and the equality case at the endpoint. -/
theorem violation (U V : Matrix ι E ℂ)
    (hu : U * Uᴴ = diagonal fun i ↦ (base U i : ℂ)) :
    1 / 2 < ratio (base U) (V * Uᴴ) ↔
      ∃ Z : Matrix ι ι ℂ, cost (U * Uᴴ) Z < 2 * Complex.normSq (Z * (V * Uᴴ)).trace := by
  constructor
  · intro h
    refine ⟨optimal (base U) (V * Uᴴ), ?_⟩
    rw [hu, optimal_cost, optimal_trace, Complex.normSq_ofReal]
    nlinarith
  · rintro ⟨Z, hz⟩
    have hc : 0 ≤ cost (U * Uᴴ) Z := by
      rw [hu, cost_diagonal]
      exact Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (add_nonneg (base_nonneg _ _) (base_nonneg _ _)) (Complex.normSq_nonneg _)
    by_contra! h
    linarith [transition_bound U V Z hu, mul_le_mul_of_nonneg_right h hc]

end

end Reliability.SignalRatio
