/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.TerminalReportNorm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact tests for retaining reference blocks when the classical reader errs. -/

open Finset FTQCLean.TerminalReportNorm
open scoped BigOperators

private def dec (r : Fin 3) : Bool := r = 2

private noncomputable def noisy (_ : Unit) (r : Fin 3) : ℝ :=
  if r = 0 then 1 / 4 else if r = 1 then 1 / 2 else 1 / 4

private theorem noisy_nonneg (w : Unit) (r : Fin 3) : 0 ≤ noisy w r := by
  fin_cases r <;> norm_num [noisy]

private theorem noisy_complete (w : Unit) : (∑ r, noisy w r) = 1 := by
  norm_num [noisy, Fin.sum_univ_succ]

-- Two distinct reports leave the logical outcome unchanged.
example : wrongMass dec (fun _ : Unit => false) noisy () = 1 / 4 := by
  norm_num [dec, wrongMass, noisy, Fin.sum_univ_succ]

-- Use a signed input. Changing the decoded record, and not the reference
-- entry itself, incurs two opposite terms of magnitude 3/4.
example :
    (∑ q : Bool, ‖signedColumn dec (fun _ : Unit => false) noisy q () (-3 : ℝ)‖) = 3 / 2 := by
  rw [signed_column_norm dec _ noisy_nonneg noisy_complete]
  norm_num [dec, wrongMass, noisy, Fin.sum_univ_succ]

-- Corrupt every raw symbol in the model but merge both reports into the
-- same decoded label. The induced signed deviation is exactly zero.
example :
    (∑ q : Bool, ‖signedColumn (fun _ : Fin 3 => false)
      (fun _ : Unit => false) noisy q () (11 : ℝ)‖) = 0 := by
  rw [signed_column_norm _ _ noisy_nonneg noisy_complete]
  simp [wrongMass]

private def flipWeight (w r : Bool) : ℝ := if r = !w then 1 else 0

-- Even two completely wrong columns can cancel after the true records are
-- summed. A reader bound must be imposed before this summation.
example (q : Bool) :
    FTQCLean.RecordColumnNorm.run (signedColumn id id flipWeight) (fun _ => (1 : ℝ)) q = 0 := by
  cases q <;> simp [FTQCLean.RecordColumnNorm.run, signedColumn, reportColumn, idealColumn,
    bucket, flipWeight]

example : wrongMass id id flipWeight false = 1 := by
  simp [wrongMass, flipWeight]
