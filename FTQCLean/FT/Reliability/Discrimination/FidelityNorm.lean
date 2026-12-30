/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Discrimination.FidelityFactor
import QICLean.Analysis.TraceInequality.RootFidelity
import QICLean.Analysis.TraceInequality.SchattenVariational
import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra
import QICLean.Analysis.TraceNorm.WeightedRectangular

/-!
# The factorization formula for root fidelity

This identifies the factorization inequality used in the product
argument with a lower bound for QICLean's root fidelity, evaluated
on the two physical outputs. The vectors may have any norm, and all
auxiliary ranks are allowed.
-/

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Reliability.Bath

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

section

variable [DecidableEq A]

theorem norm_factor (X : Matrix A A ℂ) :
    ∃ R S : Matrix A A ℂ, R * Sᴴ = X ∧ hs R * hs S = X.rectangularTraceNorm ^ 2 := by
  obtain ⟨U, hu, he⟩ := exists_unitary_mul_abs X
  have ht : Uᴴ * U = 1 := hu.1
  let V := CFC.sqrt (CFC.abs X)
  have hv : Vᴴ = V := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hv' : V * V = CFC.abs X := CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg _)
  refine ⟨U * V, V, ?_, ?_⟩
  · rw [hv, Matrix.mul_assoc, hv', ← he]
  · rw [hs, hs, conjTranspose_mul, hv, ← Matrix.mul_assoc, Matrix.mul_assoc V Uᴴ U, ht,
      Matrix.mul_one, hv', rectangularTraceNorm_eq_re_trace_abs, sq]

theorem norm_le_factor (R S : Matrix A B ℂ) :
    (R * Sᴴ).rectangularTraceNorm ^ 2 ≤ hs R * hs S := by
  obtain ⟨U, hu, he⟩ := exists_unitary_mul_abs (R * Sᴴ)
  have ht : Uᴴ * U = 1 := hu.1
  have ht' : U * Uᴴ = 1 := hu.2
  have hh : (Sᴴ * (Uᴴ * R)).trace.re = (R * Sᴴ).rectangularTraceNorm := by
    rw [← Matrix.mul_assoc, trace_mul_cycle, trace_mul_comm _ Uᴴ, he,
      ← Matrix.mul_assoc, ht, one_mul, rectangularTraceNorm_eq_re_trace_abs, ← he]
  have hb : (R * Sᴴ).rectangularTraceNorm ≤ ‖(Sᴴ * (Uᴴ * R)).trace‖ :=
    hh ▸ Complex.re_le_norm _
  refine le_trans (pow_le_pow_left₀ (rectangularTraceNorm_nonneg _) hb 2) ?_
  have h := norm_trace_conjTranspose_mul_sq_le_frobeniusNormSq S (Uᴴ * R)
  rw [frobeniusNormSq, frobeniusNormSq,
    ← trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq,
    ← trace_conjTranspose_mul_self_re_eq_frobenius_norm_sq, conjTranspose_mul,
    conjTranspose_conjTranspose, ← Matrix.mul_assoc (Rᴴ * U), Matrix.mul_assoc Rᴴ U Uᴴ,
    ht', Matrix.mul_one, mul_comm] at h
  exact h


private theorem transpose_norm_le (X : Matrix A A ℂ) :
    Xᵀ.rectangularTraceNorm ^ 2 ≤ X.rectangularTraceNorm ^ 2 := by
  obtain ⟨R, S, he, hc⟩ := norm_factor X
  rw [← hc, ← he, transpose_mul]
  have hu (U : Matrix A A ℂ) : Uᴴᵀᴴ = Uᵀ := by
    rw [conjTranspose_transpose, ← transpose_conjTranspose, conjTranspose_conjTranspose]
  have h (U : Matrix A A ℂ) : hs Uᴴᵀ = hs U := by
    rw [hs, hs, ← trace_transpose (Uᴴ * U), transpose_mul]
    rw [hu]
  have hh := norm_le_factor Sᴴᵀ Rᴴᵀ
  rw [h, h, mul_comm, hu] at hh
  exact hh

theorem norm_transpose_sq (X : Matrix A A ℂ) :
    Xᵀ.rectangularTraceNorm ^ 2 = X.rectangularTraceNorm ^ 2 := by
  exact le_antisymm (transpose_norm_le X) (by simpa using transpose_norm_le Xᵀ)

end

open scoped Classical in
private theorem norm_gram {C : Type} [Fintype C] [DecidableEq C]
    (U : Matrix A B ℂ) (V : Matrix A C ℂ) :
    (Uᴴ * V).rectangularTraceNorm =
      (CFC.sqrt (U * Uᴴ) * V).rectangularTraceNorm := by
  classical
  have hv := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (U * Uᴴ))).isHermitian
  rw [rectangularTraceNorm_eq_re_trace_sqrt_gram,
    rectangularTraceNorm_eq_re_trace_sqrt_gram, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hv.eq, Matrix.mul_assoc Vᴴ U,
    Matrix.mul_assoc Vᴴ (CFC.sqrt _), ← Matrix.mul_assoc U Uᴴ V,
    ← Matrix.mul_assoc (CFC.sqrt _) (CFC.sqrt _) V,
    CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose U).nonneg]

theorem root_gram [DecidableEq A] [DecidableEq B] (U V : Matrix A B ℂ) :
    rootFidelity (U * Uᴴ) (V * Vᴴ) = (Vᴴ * U).rectangularTraceNorm := by
  have hv := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (V * Vᴴ))).isHermitian
  rw [rootFidelity, ← rectangularTraceNorm_square, rectangularTraceNorm_reindex, norm_gram,
    ← rectangularTraceNorm_conjTranspose (_ * U), conjTranspose_mul, hv.eq, norm_gram]


/-- The factorization condition is exactly a bound on squared root
fidelity for two outputs on unnormalized vectors. -/
theorem fidelity_iff [DecidableEq B] {K : KrausFamily A B} {a : ℝ} :
    Fidelity K a ↔ 0 ≤ a ∧ ∀ u v : A → ℂ,
      a * (mass u * mass v) ≤ rootFidelity (K.map (dyad u u)) (K.map (dyad v v)) ^ 2 := by
  classical
  have he (u v : A → ℂ) :
      rootFidelity (K.map (dyad u u)) (K.map (dyad v v)) ^ 2 =
        (env K (dyad u v)).rectangularTraceNorm ^ 2 := by
    rw [map_dyad, map_dyad, env_dyad, root_gram, norm_transpose_sq]
  constructor
  · intro h
    refine ⟨h.1, fun u v ↦ ?_⟩
    obtain ⟨R, S, hx, hc⟩ := norm_factor (env K (dyad u v))
    rw [he, ← hc]
    exact h.2 u v R S hx
  · intro h
    refine ⟨h.1, ?_⟩
    intro u v J _ R S hx
    refine le_trans (h.2 u v) ?_
    rw [he, ← hx]
    exact norm_le_factor R S

end

end Reliability.Bath
