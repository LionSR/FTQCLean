/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Perturbation theory for linear systems

Let `A : E ≃L[𝕜] F` be invertible and `A x = b`, with condition number
`κ(A) = ‖A‖ ‖A⁻¹‖`.

* `rhs_perturbation`: if `A (x + Δx) = b + Δb` then `‖Δx‖ ‖b‖ ≤ κ(A) ‖Δb‖ ‖x‖`, i.e.
  `‖Δx‖/‖x‖ ≤ κ(A) ‖Δb‖/‖b‖`.
* `matrix_perturbation`: if `(A + ΔA)(x + Δx) = b` and `η = ‖A⁻¹‖ ‖ΔA‖ < 1`, then
  `‖Δx‖ ≤ η / (1 - η) · ‖x‖`.
* `error_le_residual`: an approximate solution `x̂` with residual `r = b - A x̂` satisfies
  `‖x̂ - x‖ ≤ ‖A⁻¹‖ ‖r‖`.
* `backward_error_lower`, `backward_error_exists`: the **Rigal–Gaches theorem**.  The smallest
  perturbation `ΔA` with `(A + ΔA) x̂ = b` has norm exactly `‖r‖ / ‖x̂‖`.  Any such `ΔA` has
  `‖ΔA‖ ≥ ‖r‖/‖x̂‖`, and the rank-one map `y ↦ ⟪x̂, y⟫ r / ‖x̂‖²` attains it.
-/

open ContinuousLinearMap

namespace LinearSystemPerturbation

section Normed

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] (A : E ≃L[𝕜] F)

/-- Condition number `κ(A) = ‖A‖ ‖A⁻¹‖`. -/
noncomputable def cond : ℝ := ‖(A : E →L[𝕜] F)‖ * ‖(A.symm : F →L[𝕜] E)‖

/-- **Right-hand side perturbation**: `‖Δx‖ ‖b‖ ≤ κ(A) ‖Δb‖ ‖x‖`. -/
theorem rhs_perturbation {x Δx : E} {b Δb : F} (hx : A x = b) (hΔ : A (x + Δx) = b + Δb) :
    ‖Δx‖ * ‖b‖ ≤ cond A * ‖Δb‖ * ‖x‖ := by
  have hΔx : Δx = A.symm Δb := by
    rw [map_add, hx] at hΔ
    have : A Δx = Δb := add_left_cancel hΔ
    rw [← this, ContinuousLinearEquiv.symm_apply_apply]
  have h1 : ‖Δx‖ ≤ ‖(A.symm : F →L[𝕜] E)‖ * ‖Δb‖ := by
    rw [hΔx]; exact (A.symm : F →L[𝕜] E).le_opNorm Δb
  have h2 : ‖b‖ ≤ ‖(A : E →L[𝕜] F)‖ * ‖x‖ := by
    rw [← hx]; exact (A : E →L[𝕜] F).le_opNorm x
  calc ‖Δx‖ * ‖b‖ ≤ (‖(A.symm : F →L[𝕜] E)‖ * ‖Δb‖) * (‖(A : E →L[𝕜] F)‖ * ‖x‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = cond A * ‖Δb‖ * ‖x‖ := by unfold cond; ring

/-- **Residual bound**: `‖x̂ - x‖ ≤ ‖A⁻¹‖ ‖b - A x̂‖`. -/
theorem error_le_residual {x xh : E} {b : F} (hx : A x = b) :
    ‖xh - x‖ ≤ ‖(A.symm : F →L[𝕜] E)‖ * ‖b - A xh‖ := by
  have : xh - x = A.symm (A xh - b) := by
    rw [map_sub, ContinuousLinearEquiv.symm_apply_apply, ← hx,
      ContinuousLinearEquiv.symm_apply_apply]
  rw [this, ← norm_neg (b - A xh), neg_sub]
  exact (A.symm : F →L[𝕜] E).le_opNorm _

/-- **Matrix perturbation**: if `(A + ΔA)(x + Δx) = b` and `η = ‖A⁻¹‖ ‖ΔA‖ < 1` then
`‖Δx‖ ≤ η/(1 - η) ‖x‖`. -/
theorem matrix_perturbation (ΔA : E →L[𝕜] F) {x Δx : E} {b : F} (hx : A x = b)
    (hΔ : A (x + Δx) + ΔA (x + Δx) = b)
    (hη : ‖(A.symm : F →L[𝕜] E)‖ * ‖ΔA‖ < 1) :
    ‖Δx‖ ≤ ‖(A.symm : F →L[𝕜] E)‖ * ‖ΔA‖ / (1 - ‖(A.symm : F →L[𝕜] E)‖ * ‖ΔA‖) * ‖x‖ := by
  set η := ‖(A.symm : F →L[𝕜] E)‖ * ‖ΔA‖
  have hΔx : Δx = -A.symm (ΔA (x + Δx)) := by
    rw [map_add, hx] at hΔ
    have : A Δx = -ΔA (x + Δx) := by
      rw [eq_neg_iff_add_eq_zero]
      have := congrArg (· - b) hΔ
      simp only [sub_self] at this
      rw [← this]; abel
    rw [← map_neg, ← this, ContinuousLinearEquiv.symm_apply_apply]
  have h1 : ‖Δx‖ ≤ η * (‖x‖ + ‖Δx‖) := by
    calc ‖Δx‖ = ‖A.symm (ΔA (x + Δx))‖ := by conv_lhs => rw [hΔx, norm_neg]
      _ ≤ ‖(A.symm : F →L[𝕜] E)‖ * ‖ΔA (x + Δx)‖ :=
          (A.symm : F →L[𝕜] E).le_opNorm _
      _ ≤ ‖(A.symm : F →L[𝕜] E)‖ * (‖ΔA‖ * ‖x + Δx‖) :=
          mul_le_mul_of_nonneg_left (ΔA.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖(A.symm : F →L[𝕜] E)‖ * (‖ΔA‖ * (‖x‖ + ‖Δx‖)) := by
          gcongr; exact norm_add_le _ _
      _ = η * (‖x‖ + ‖Δx‖) := by ring
  have hpos : 0 < 1 - η := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
  nlinarith [norm_nonneg Δx]

end Normed

section Inner

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Rigal–Gaches, lower bound**: any `ΔA` with `(A + ΔA) x̂ = b` has
`‖r‖ ≤ ‖ΔA‖ ‖x̂‖`, where `r = b - A x̂`. -/
theorem backward_error_lower (A ΔA : E →L[𝕜] F) {xh : E} {b : F} (h : A xh + ΔA xh = b) :
    ‖b - A xh‖ ≤ ‖ΔA‖ * ‖xh‖ := by
  have : b - A xh = ΔA xh := by rw [← h]; abel
  rw [this]
  exact ΔA.le_opNorm xh

/-- **Rigal–Gaches, attainment**: the rank-one perturbation `ΔA y = ⟪x̂, y⟫ r / ‖x̂‖²` solves
`(A + ΔA) x̂ = b` and has `‖ΔA y‖ ≤ (‖r‖ / ‖x̂‖) ‖y‖`. -/
theorem backward_error_exists (A : E →L[𝕜] F) {xh : E} (hxh : xh ≠ 0) (b : F) :
    ∃ ΔA : E →L[𝕜] F, A xh + ΔA xh = b ∧ ∀ y, ‖ΔA y‖ ≤ ‖b - A xh‖ / ‖xh‖ * ‖y‖ := by
  set r := b - A xh
  have hn : 0 < ‖xh‖ := norm_pos_iff.2 hxh
  let ΔA : E →L[𝕜] F :=
    ((((‖xh‖ ^ 2 : ℝ) : 𝕜))⁻¹ • (innerSL 𝕜 xh)).smulRight r
  refine ⟨ΔA, ?_, fun y => ?_⟩
  · have : ΔA xh = r := by
      simp only [ΔA, smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, inv_mul_cancel₀, one_smul]
      exact_mod_cast (pow_pos hn 2).ne'
    rw [this]; simp [r]
  · simp only [ΔA, smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, norm_smul,
      norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg ‖xh‖)]
    calc (‖xh‖ ^ 2)⁻¹ * ‖inner 𝕜 xh y‖ * ‖r‖ ≤ (‖xh‖ ^ 2)⁻¹ * (‖xh‖ * ‖y‖) * ‖r‖ := by
          gcongr; exact norm_inner_le_norm _ _
      _ = ‖r‖ / ‖xh‖ * ‖y‖ := by field_simp

end Inner

end LinearSystemPerturbation
