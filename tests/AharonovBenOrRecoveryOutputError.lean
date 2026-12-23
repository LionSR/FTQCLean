/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.RecoveryOutputError
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-! Exact two-level checks of the unconditional recovery error bound. -/

open Matrix FTQCLean.AharonovBenOr
open scoped Matrix BigOperators ComplexOrder

noncomputable section

/-- Keeping the same environment record preserves the cross entry. -/
example : recoveryReduced (fun (_ : Fin 2) (_ : Unit) => (1 : ℂ)) 0 1 = 1 := by
  simp

/-- Putting the two amplitudes in different environment records removes
that entry, even though neither population vanishes. -/
example : recoveryReduced (fun i j : Fin 2 => if i = j then (1 : ℂ) else 0) 0 1 = 0 := by
  simp

private def ideal : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
private def err : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1 / 4]

private theorem ideal_pos : ideal.PosSemidef := by
  convert posSemidef_vecMulVec_self_star (![1, 0] : Fin 2 → ℂ) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [ideal, Matrix.diagonal, vecMulVec]

private theorem err_pos : err.PosSemidef := by
  convert posSemidef_vecMulVec_self_star (![0, 1 / 2] : Fin 2 → ℂ) using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [err, Matrix.diagonal, vecMulVec, Complex.conj_ofNat]

/-- An orthogonal bad branch of mass 1/4 can cost a full 1/2
in trace norm; the upper bound does not divide by success mass. -/
example : traceNorm (((3 / 4 : ℂ) • ideal + err) - ideal) = 1 / 2 := by
  have ht : ideal.trace = 1 := by norm_num [ideal, Matrix.trace, Fin.sum_univ_two]
  have he : err.trace.re = 1 / 4 := by
    norm_num [err, Matrix.trace, Fin.sum_univ_two, Complex.div_re]
  have h := recoveryTraceNorm_of_bad ideal err ideal_pos ht err_pos (1 / 4) he
  have hc : 1 - ((1 / 4 : ℝ) : ℂ) = 3 / 4 := by norm_num
  rw [hc] at h
  apply le_antisymm (by linarith only [h])
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![-1, 1]
  have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [U, Matrix.diagonal, Matrix.one_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have htrace : ((((3 / 4 : ℂ) • ideal + err) - ideal)ᴴ * U).trace = 1 / 2 := by
    norm_num [U, ideal, err, Matrix.trace, Matrix.diagonal, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, Complex.conj_ofNat]
  have hlow := norm_trace_conjTranspose_mul_unitary_le (((3 / 4 : ℂ) • ideal + err) - ideal) hU
  rw [htrace, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)] at hlow
  exact hlow

end
