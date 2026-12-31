/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The rank-one operator `|ψ⟩⟨ψ|`

`Matrix.pureProj ψ` is the operator `|ψ⟩⟨ψ|` of a vector `ψ`; for a unit vector it is the
projector onto `ψ`.
-/

namespace Matrix

open scoped ComplexOrder

variable {α β : Type*}

/-- The operator `|ψ⟩⟨ψ|`. -/
def pureProj (ψ : α → ℂ) : Matrix α α ℂ := vecMulVec ψ (star ψ)

theorem pureProj_smul (c : ℂ) (v : α → ℂ) : pureProj (c • v) = (c * star c) • pureProj v := by
  ext i j
  simp only [pureProj, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul',
    Matrix.smul_apply]
  ring

/-- A phase disappears in the density matrix. -/
theorem pureProj_smul_of_star_mul_self {c : ℂ} (hc : star c * c = 1) (v : α → ℂ) :
    pureProj (c • v) = pureProj v := by
  rw [pureProj_smul, mul_comm, hc, one_smul]

theorem pureProj_smul_of_norm {c : ℂ} (hc : ‖c‖ = 1) (v : α → ℂ) : pureProj (c • v) = pureProj v :=
  pureProj_smul_of_star_mul_self (by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp) v

theorem pureProj_zero : pureProj (0 : α → ℂ) = 0 := by
  ext i j
  simp [pureProj, vecMulVec_apply]

theorem conjTranspose_pureProj (ψ : α → ℂ) : (pureProj ψ)ᴴ = pureProj ψ := by
  simp [pureProj, conjTranspose_vecMulVec]

theorem isHermitian_pureProj (ψ : α → ℂ) : (pureProj ψ).IsHermitian :=
  conjTranspose_pureProj ψ

theorem pureProj_posSemidef [Finite α] (ψ : α → ℂ) : (pureProj ψ).PosSemidef :=
  posSemidef_vecMulVec_self_star ψ

variable [Fintype α]

theorem pureProj_mulVec (ψ v : α → ℂ) : pureProj ψ *ᵥ v = (star ψ ⬝ᵥ v) • ψ := by
  funext i
  simp only [pureProj, mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Pi.star_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem pureProj_mulVec_rect (A : Matrix β α ℂ) (v : α → ℂ) :
    pureProj (A *ᵥ v) = A * pureProj v * Aᴴ := by
  rw [pureProj, pureProj, star_mulVec, mul_vecMulVec, vecMulVec_mul]

theorem trace_pureProj (ψ : α → ℂ) : (pureProj ψ).trace = star ψ ⬝ᵥ ψ := by
  simp only [pureProj, Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem pureProj_mul_pureProj (ψ φ : α → ℂ) :
    pureProj ψ * pureProj φ = (star ψ ⬝ᵥ φ) • vecMulVec ψ (star φ) := by
  rw [pureProj, pureProj, vecMulVec_mul_vecMulVec, vecMulVec_smul]

theorem pureProj_mul_self {ψ : α → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    pureProj ψ * pureProj ψ = pureProj ψ := by
  rw [pureProj_mul_pureProj, hψ, one_smul, pureProj]

/-- Compressing by `|ψ⟩⟨ψ|` multiplies it by the expectation value:
`|ψ⟩⟨ψ| ρ |ψ⟩⟨ψ| = ⟨ψ|ρ|ψ⟩ |ψ⟩⟨ψ|`. -/
theorem pureProj_mul_mul_pureProj (ψ : α → ℂ) (ρ : Matrix α α ℂ) :
    pureProj ψ * ρ * pureProj ψ = (star ψ ⬝ᵥ (ρ *ᵥ ψ)) • pureProj ψ := by
  rw [pureProj, vecMulVec_mul, vecMulVec_mul_vecMulVec, ← Matrix.dotProduct_mulVec,
    vecMulVec_smul]

theorem trace_mul_pureProj (ω : Matrix α α ℂ) (ψ : α → ℂ) :
    (ω * pureProj ψ).trace = star ψ ⬝ᵥ ω *ᵥ ψ := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, pureProj, vecMulVec_apply, dotProduct,
    mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Matrix
