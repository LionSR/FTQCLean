/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.KrausRecordTraceNorm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact two-outcome regressions for the retained reference column. -/

open Matrix Finset FTQCLean.KrausRecordTraceNorm
open scoped BigOperators Matrix ComplexOrder MatrixOrder

private def takeRow (o : Fin 2) : Matrix (Fin 1) (Fin 2) ℂ :=
  fun _ i => if o = i then 1 else 0

private theorem takeRow_complete : ∑ o : Fin 2, (takeRow o)ᴴ * takeRow o = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [takeRow, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private def xOff : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

private theorem xOff_herm : xOff.IsHermitian := by
  change xOffᴴ = xOff
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xOff]

-- The output dimension shrinks. The unmeasured reference does not.
example (R : Type) [Finite R] [DecidableEq R] {n m : ℕ} (i : Fin n ≃ R × Fin 2)
    (j : Fin m ≃ R × Fin 1) (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) :
    (∑ o, traceNorm (referenced i j (takeRow o) * X * (referenced i j (takeRow o))ᴴ)) ≤
      traceNorm X :=
  referenced_sum_outcome_traceNorm_le takeRow takeRow_complete i j X hX

-- Off-diagonal signed input is annihilated in both actual outcome blocks.
example (o : Fin 2) : takeRow o * xOff * (takeRow o)ᴴ = 0 := by
  ext i j
  fin_cases o <;> fin_cases i <;> fin_cases j <;>
    norm_num [takeRow, xOff, Matrix.mul_apply, Fin.sum_univ_succ]

example : (∑ o, traceNorm (takeRow o * xOff * (takeRow o)ᴴ)) ≤ traceNorm xOff :=
  sum_outcome_traceNorm_le takeRow takeRow_complete xOff xOff_herm

example (R : Type) [DecidableEq R] {n : ℕ} (i : Fin n ≃ R × Fin 2)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    referenced i i (1 : Matrix (Fin 2) (Fin 2) ℂ) * X *
      (referenced i i (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = X := by
  rw [referenced_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

-- Even though the physical output is a scalar, both outcomes together
-- retain the input trace rather than only one outcome's trace.
example :
    (∑ o, traceNorm (takeRow o * (1 : Matrix (Fin 2) (Fin 2) ℂ) * (takeRow o)ᴴ)) = 2 := by
  rw [sum_outcome_traceNorm_of_psd takeRow takeRow_complete _ Matrix.PosSemidef.one]
  norm_num
