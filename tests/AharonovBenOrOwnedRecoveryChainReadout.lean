/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.OwnedRecoveryChainReadout

/-! Conditional feedback uses the original measurement record, not an
independent sample from the later branch alphabet. -/

open Matrix FTQCLean.AharonovBenOr.TwoBlockSumBoundary
open scoped Matrix BigOperators

private def project (a : Bool) : Matrix Bool Bool ℂ := fun i j =>
  if i = a ∧ j = a then 1 else 0

private def resetStep (a : Bool) (_ : Unit) : Matrix Bool Bool ℂ := fun i j =>
  if i = xor j a then 1 else 0

/-- Measuring and conditionally flipping keeps the full Gram matrix
even though neither measurement branch is trace-preserving. -/
example :
    (∑ e : Sigma (fun _ : Bool => Unit),
      (resetStep e.1 e.2 * project e.1)ᴴ * (resetStep e.1 e.2 * project e.1)) = 1 := by
  apply recordedOperator_complete
  · ext i j
    cases i <;> cases j <;>
      simp [project, Matrix.mul_apply]
  · intro a
    ext i j
    cases a <;> cases i <;> cases j <;>
      simp [resetStep, Matrix.mul_apply]

/-- Every actual branch resets the output bit, whereas replacing
the record-dependent reset by the false-record operation leaks a one. -/
example :
    (∀ a, (resetStep a () * project a) true true = 0) ∧
      (resetStep false () * project true) true true = 1 := by
  constructor
  · intro a
    cases a <;> simp [resetStep, project, Matrix.mul_apply]
  · simp [resetStep, project, Matrix.mul_apply]
