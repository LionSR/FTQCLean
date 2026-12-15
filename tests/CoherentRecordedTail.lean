/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.CoherentRecordedTail
/-! # Regression checks for coherent continuations and fine records -/

open FTQCLean.CoherentRecordedTail Matrix

-- Discarding the fine flag retains both probabilities, not their signed sum.
example :
    output (fun (_ : Bool) (_ : Unit) => ()) (fun e _ (_ : Unit × Unit) =>
      if e then (1 : ℂ) else -1) () () () = 2 := by
  norm_num [output, Fintype.sum_bool, Fintype.sum_unique, star_one, star_neg]

-- Rejection here is complete cancellation within *one* branch.
example : (∑ e : Bool, (if e then (1 : ℂ) else -1)) = 0 := by
  simp

-- The equal logical vector need not be a basis vector: its off-diagonal
-- survives a common scratch factor even if only one fine branch is accepted.
example :
    output (fun e (_ : Unit) => e) (fun (_ : Bool) _ (p : Bool × Unit) =>
      if p.1 then (2 : ℂ) else 3) true true false = 6 := by
  norm_num [output, Fintype.sum_bool, Fintype.sum_unique]

open scoped Matrix in
example :
    maskInput id true (1 : Matrix Bool Bool ℂ) *ᵥ (fun _ => 1) =
      fun a => if a then 1 else 0 := by
  rw [maskInput_mulVec, Matrix.one_mulVec]
  funext a
  cases a <;> simp
