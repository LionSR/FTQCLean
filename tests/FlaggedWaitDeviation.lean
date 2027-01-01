/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.FlaggedWaitDeviation

/-! Regression checks for the linear jump-rate estimate. -/

open Matrix Finset
open scoped Matrix BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace FTQCLean.FlaggedWaitDeviation.Tests

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

private noncomputable def scalarJump {n : ℕ} (p : ℝ) (_ : Unit) : M n :=
  Real.sqrt p • (1 : M n)

private theorem scalar_gram {n : ℕ} {p : ℝ} (hp : 0 ≤ p) :
    ∑ o : Unit, (scalarJump (n := n) p o)ᴴ * scalarJump p o = p • (1 : M n) := by
  simp [scalarJump, smul_smul, Real.mul_self_sqrt hp]

private theorem scalar_main {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (h₁ : p ≤ 1) :
    mainWait (scalarJump p : Unit → M n) = Real.sqrt (1 - p) • (1 : M n) := by
  unfold mainWait
  rw [scalar_gram hp]
  apply CFC.sqrt_unique _ (smul_nonneg (Real.sqrt_nonneg _) zero_le_one)
  simp [smul_smul, Real.mul_self_sqrt (sub_nonneg.mpr h₁), sub_smul]

/-- Keeping the jump flag gives exact equality for every rate, on arbitrary
signed input, so the uniform factor 2 cannot be lowered. -/
example {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (h₁ : p ≤ 1) (X : M n) :
    traceNorm (X - mainWait (scalarJump p) * X * (mainWait (scalarJump p))ᴴ) +
      (∑ o : Unit, traceNorm (scalarJump p o * X * (scalarJump p o)ᴴ)) =
      2 * p * traceNorm X := by
  rw [scalar_main hp h₁]
  simp only [scalarJump, Fintype.sum_unique, conjTranspose_smul, star_trivial, conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
    Real.mul_self_sqrt hp, Real.mul_self_sqrt (sub_nonneg.mpr h₁)]
  rw [sub_smul, one_smul, sub_sub_cancel]
  change traceNorm ((p : ℂ) • X) + traceNorm ((p : ℂ) • X) = _
  rw [traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
  ring

/-- With no jumps the supplied square-root factor reduces to exact idle. -/
example {n : ℕ} : mainWait (fun _ : Unit => (0 : M n)) = 1 := by
  simp [mainWait, CFC.sqrt_one]

/-- At the opposite endpoint, the entire column moves to the jump flag. -/
example {n : ℕ} : mainWait (fun _ : Unit => (1 : M n)) = 0 := by
  simp [mainWait, CFC.sqrt_zero]

/-- The placed positive square root commutes with adjoining a reference. -/
example (e : Fin 2 ≃ Fin 2 × Fin 1) {p : ℝ} (hp : 0 ≤ p) (h₁ : p ≤ 1) :
    mainWait (fun o => KrausRecordTraceNorm.referenced e e (scalarJump p o)) =
      Real.sqrt (1 - p) • (1 : M 2) := by
  have hL : ∑ o : Unit, (scalarJump (n := 1) p o)ᴴ * scalarJump p o ≤ 1 := by
    rw [scalar_gram hp]
    simpa using smul_le_smul_of_nonneg_right h₁ (zero_le_one : (0 : M 1) ≤ 1)
  rw [referenced_mainWait e (scalarJump p) hL, scalar_main hp h₁]
  ext i j
  simp only [KrausRecordTraceNorm.referenced_apply, Matrix.smul_apply, Matrix.one_apply]
  by_cases hh : i = j
  · subst j
    simp
  · have hf : (e i).1 ≠ (e j).1 := by
      intro he
      apply hh
      exact e.injective (Prod.ext he (Subsingleton.elim _ _))
    simp [hh, hf]

end FTQCLean.FlaggedWaitDeviation.Tests
