/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.ScheduleEvaluation
/-! Regression checks for chronological composition and fresh-coordinate deletion. -/

open FTQCLean.RecordChronology
open FTQCLean.AharonovBenOr.NativeFlaggedSUM

noncomputable section

-- The empty tail does not change the first operation.
example (x : ℝ) (f : Fin 1 → ℝ →ₗ[ℝ] ℝ) :
    eval (fun _ => ℝ) 1 x f = f 0 x := by
  rw [eval_succ, eval_zero]

-- Chronological order applies the second map to the first result.
example (x : ℝ) (f : Fin 2 → ℝ →ₗ[ℝ] ℝ) :
    eval (fun _ => ℝ) 2 x f = f 1 (f 0 x) := by
  rw [eval_succ, eval_succ, eval_zero]
  rw [show (0 : Fin 1).succ = 1 from Fin.ext rfl]

-- Erasing a strict subset leaves an unaddressed record label intact.
example (v : Fin 2 → Bool) :
    eraseTape (fun (j : Fin 2) w => Function.update w j false)
      (fun _ : Fin 1 => 0) v 1 = v 1 := by
  simp [eraseTape]


end
