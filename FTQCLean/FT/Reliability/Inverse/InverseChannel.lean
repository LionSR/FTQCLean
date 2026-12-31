/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Inverse.InverseSteering
import QICLean.Algebra.Unitary.MatrixUnitaryBetween

/-!
# An inverse moment inequality with a depolarizing factor

Adding a depolarizing qubit with Bloch contraction r multiplies the
upper bound on the trace of the inverse by 4 / (1 − r²). The partner
channel is arbitrary, and the input to the product may be entangled.
-/

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

namespace Reliability.Inverse

noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private theorem commute (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (U : Matrix Q Q ℂ)
    (ρ : Joint A) :
    idTensorMap T ((U ⊗ₖ 1) * ρ * (U ⊗ₖ 1)ᴴ) =
      (U ⊗ₖ 1) * idTensorMap T ρ * (U ⊗ₖ 1)ᴴ := by
  have he : idTensorMapLM T ∘ₗ singleKrausMap (U ⊗ₖ (1 : Matrix A A ℂ)) =
      singleKrausMap (U ⊗ₖ (1 : Matrix B B ℂ)) ∘ₗ idTensorMapLM T := by
    apply linearMap_ext_kronecker
    intro X Y
    simp only [LinearMap.comp_apply, idTensorMapLM_apply, singleKrausMap_apply,
      conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul, mul_one,
      idTensorMap_kronecker]
  exact DFunLike.congr_fun he ρ

private theorem aligned_basis (ρ : Joint A) (hρ : ρ.PosSemidef) :
    ∃ U : Matrix Q Q ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      let σ := (U ⊗ₖ 1) * ρ * (U ⊗ₖ 1)ᴴ
      σ.partialTraceRight 0 1 = 0 ∧ σ.partialTraceRight 1 0 = 0 := by
  let H := hρ.partialTraceRight.isHermitian
  let V : Matrix Q Q ℂ := H.eigenvectorUnitary
  have h₁ : Vᴴ * V = 1 := H.eigenvectorUnitary.property.1
  have h₂ : V * Vᴴ = 1 := H.eigenvectorUnitary.property.2
  refine ⟨Vᴴ, by rw [conjTranspose_conjTranspose, h₂],
    by rw [conjTranspose_conjTranspose, h₁], ?_⟩
  dsimp only
  rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    partialTraceRight_kronecker_one_mul_mul]
  have h := H.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at h
  change ρ.partialTraceRight = V * _ * Vᴴ at h
  rw [h, ← Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Vᴴ, h₁, one_mul,
    Matrix.mul_assoc, h₁, mul_one]
  simp

private theorem depol_commute {U : Matrix Q Q ℂ} (h₁ : Uᴴ * U = 1) (h₂ : U * Uᴴ = 1)
    (ρ : Joint A) (r : ℝ) :
    depol r ((U ⊗ₖ 1) * ρ * (U ⊗ₖ 1)ᴴ) =
      (U ⊗ₖ 1) * depol r ρ * (U ⊗ₖ 1)ᴴ := by
  simp only [depol, firstId, conjTranspose_kronecker, conjTranspose_one,
    partialTraceLeft_kronecker_one_conj h₁, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    ← mul_kronecker_mul, mul_one, one_mul, h₂]

private theorem recover {X U : Matrix A A ℂ} (h₁ : Uᴴ * U = 1) (h₂ : U * Uᴴ = 1)
    (hx : (U * X * Uᴴ).PosDef) :
    X.PosDef ∧ X⁻¹.trace = (U * X * Uᴴ)⁻¹.trace := by
  have he : Uᴴ * (U * X * Uᴴ) * Uᴴᴴ = X := by
    rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ,
      h₁, one_mul, Matrix.mul_assoc, h₁, mul_one]
  have hp := hx.mul_mul_conjTranspose_of_mul_conjTranspose_eq_one Uᴴ
    (by rw [conjTranspose_conjTranspose, h₁])
  rw [he] at hp
  have hi : (U * X * Uᴴ)⁻¹ = U * X⁻¹ * Uᴴ := by
    apply inv_eq_right_inv
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, h₁,
      one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X, right hp, one_mul, h₂]
  exact ⟨hp, by rw [hi, trace_mul_comm _ Uᴴ, ← Matrix.mul_assoc, h₁, one_mul]⟩

/-- The order-one inverse moment bound with a qubit depolarizing factor. -/
theorem Moment.depolarizing {T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} {h : ℝ}
    (hm : Moment T h) (hc : IsKrausCPTP T) {ρ : Joint A}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    (depol r (idTensorMap T ρ)).PosDef ∧
      (1 - r ^ 2) * (depol r (idTensorMap T ρ))⁻¹.trace.re ≤ 4 * h := by
  obtain ⟨U, h₁, h₂, hu, hv⟩ := aligned_basis ρ hρ
  have he : ((U ⊗ₖ 1) * ρ * (U ⊗ₖ 1)ᴴ).trace = 1 := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, h₁, one_mul, one_kronecker_one, one_mul, ht]
  have hp := hm.aligned hc (hρ.mul_mul_conjTranspose_same (U ⊗ₖ 1)) he hu hv hr hr'
  rw [commute, depol_commute h₁ h₂] at hp
  have hv₁ : (U ⊗ₖ (1 : Matrix B B ℂ))ᴴ * (U ⊗ₖ 1) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, h₁,
      one_mul, one_kronecker_one]
  have hv₂ : (U ⊗ₖ (1 : Matrix B B ℂ)) * (U ⊗ₖ 1)ᴴ = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, h₂,
      one_mul, one_kronecker_one]
  obtain ⟨hx, htr⟩ := recover hv₁ hv₂ hp.1
  exact ⟨hx, by rw [htr]; exact hp.2⟩

end

end Reliability.Inverse
