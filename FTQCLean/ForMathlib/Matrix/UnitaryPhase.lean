/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Phases of unitary matrices

The determinant of a unitary matrix is a phase, phase multiples of unitary matrices are unitary,
and every unitary matrix is a phase times a special unitary one.
-/

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant of a unitary matrix has absolute value `1`. -/
theorem norm_det_of_mem_unitaryGroup {A : Matrix n n ℂ} (hA : A ∈ unitaryGroup n ℂ) :
    ‖A.det‖ = 1 := by
  have h := congrArg det (mem_unitaryGroup_iff'.mp hA)
  rw [det_mul, det_one, star_eq_conjTranspose, det_conjTranspose, Complex.star_def,
    Complex.conj_mul'] at h
  exact_mod_cast (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by exact_mod_cast h)

/-- A phase multiple of a unitary matrix is unitary. -/
theorem smul_mem_unitaryGroup {μ : ℂ} (hμ : ‖μ‖ = 1) {A : Matrix n n ℂ}
    (hA : A ∈ unitaryGroup n ℂ) : μ • A ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff'] at hA ⊢
  rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hA, Complex.star_def,
    Complex.conj_mul', hμ]
  simp

/-- Every unitary is a global phase times a special unitary: for `U ∈ U(n)` (`n` nonempty) there
is `μ` with `|μ| = 1` and `μ⁻¹ U ∈ SU(n)`. -/
theorem exists_phase_mem_specialUnitaryGroup [Nonempty n] (U : unitaryGroup n ℂ) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ μ⁻¹ • (U : Matrix n n ℂ) ∈ specialUnitaryGroup n ℂ := by
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (U : Matrix n n ℂ).det
    (Fintype.card_pos (α := n))
  have hμn : ‖μ‖ = 1 := by
    have h : ‖μ‖ ^ Fintype.card n = 1 := by
      rw [← norm_pow, hμ, norm_det_of_mem_unitaryGroup U.property]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp h
  have hμ0 : μ ≠ 0 := fun h => by simp [h] at hμn
  refine ⟨μ, hμn, mem_specialUnitaryGroup_iff.2
    ⟨smul_mem_unitaryGroup (by rw [norm_inv, hμn, inv_one]) U.property, ?_⟩⟩
  rw [det_smul, ← hμ, ← mul_pow, inv_mul_cancel₀ hμ0, one_pow]

end Matrix
