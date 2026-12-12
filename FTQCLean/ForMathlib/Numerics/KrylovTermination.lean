/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Numerics.ConjugateGradientRate

/-!
# Finite termination of Krylov methods

**Theorem** (`mem_krylov_card_eigenvalues`). Let `T` be self-adjoint and invertible (all
eigenvalues nonzero), and let `d` be the number of distinct eigenvalues of `T`. Then every `e`
lies in the Krylov space `𝒦_d(T e) = span{T e, T² e, …, T^d e}`. Consequently an energy-optimal
Krylov method (such as conjugate gradients, see `ConjugateGradientRate`) finds the exact
solution after at most `d` steps (`energy_eq_zero_of_card_le`).

**Proof.** `q(λ) = ∏_{μ ∈ spec T} (1 - λ/μ)` has degree `d`, `q(0) = 1` and vanishes on the
spectrum, so `q(T) e = 0`, and `e - q(T) e ∈ 𝒦_d(T e)`.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems* (2nd ed., 2003), Proposition 6.2.
-/

open RCLike Module Finset CourantFischer Polynomial ChebyshevAcceleration ConjugateGradientRate

namespace KrylovTermination

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n) {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)

/-- The distinct eigenvalues. -/
noncomputable def spec : Finset ℝ := univ.image (hT.eigenvalues hn)

/-- The annihilating polynomial `∏_{μ} (1 - X/μ)`. -/
noncomputable def annih : ℝ[X] := ∏ μ ∈ spec hn hT, (1 - C μ⁻¹ * X)

lemma natDegree_factor (μ : ℝ) : (1 - C μ⁻¹ * X).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))

lemma natDegree_annih : (annih hn hT).natDegree ≤ #(spec hn hT) := by
  rw [annih]
  refine (natDegree_prod_le _ _).trans ?_
  rw [card_eq_sum_ones]
  exact sum_le_sum fun μ _ => natDegree_factor μ

lemma eval_zero_annih : (annih hn hT).eval 0 = 1 := by
  simp [annih, eval_prod]

lemma eval_annih_eigenvalue (hne : ∀ j, hT.eigenvalues hn j ≠ 0) (j : Fin n) :
    (annih hn hT).eval (hT.eigenvalues hn j) = 0 := by
  rw [annih, eval_prod]
  refine prod_eq_zero (mem_image_of_mem _ (mem_univ j)) ?_
  simp [hne j]

/-- Every `e` lies in `𝒦_d(T e)`, `d` the number of distinct eigenvalues. -/
theorem mem_krylov_card_eigenvalues (hne : ∀ j, hT.eigenvalues hn j ≠ 0) (e : E) :
    e ∈ krylov T (T e) #(spec hn hT) := by
  have h := sub_polyApply_mem_krylov (T := T) (annih hn hT) (natDegree_annih hn hT)
    (eval_zero_annih hn hT) e
  have h0 : polyApply (annih hn hT) T e = 0 := by
    have := norm_polyApply_le hn hT (annih hn hT) le_rfl
      (fun j => by rw [eval_annih_eigenvalue hn hT hne j, abs_zero]) e
    rw [zero_mul] at this
    exact norm_le_zero_iff.1 this
  rwa [h0, sub_zero] at h

/-- An energy-optimal Krylov approximation is exact after `d` steps. -/
theorem energy_eq_zero_of_card_le (hne : ∀ j, hT.eigenvalues hn j ≠ 0)
    (hnn : ∀ j, 0 ≤ hT.eigenvalues hn j) {k : ℕ} (hk : #(spec hn hT) ≤ k) (e₀ y : E)
    (hopt : ∀ z ∈ krylov T (T e₀) k,
      re (inner 𝕜 (T (e₀ - y)) (e₀ - y)) ≤ re (inner 𝕜 (T (e₀ - z)) (e₀ - z))) :
    re (inner 𝕜 (T (e₀ - y)) (e₀ - y)) = 0 := by
  have hmem : e₀ ∈ krylov T (T e₀) k :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨⟨i, by omega⟩, rfl⟩)
      (mem_krylov_card_eigenvalues hn hT hne e₀)
  refine le_antisymm ?_ ?_
  · simpa using hopt e₀ hmem
  · rw [re_inner_eq hn hT]
    exact sum_nonneg fun j _ => mul_nonneg (hnn j) (sq_nonneg _)

end KrylovTermination
