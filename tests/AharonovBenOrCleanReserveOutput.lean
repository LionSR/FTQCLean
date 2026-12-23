/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CleanReserveOutput
import Mathlib.Data.ZMod.Basic

open scoped BigOperators
open FTQCLean.AharonovBenOr.CleanReserveOutput

private def zeroReserve (w : ZMod 3) : ℂ := if w = 0 then 1 else 0

private theorem zeroReserve_unit : ∑ w, zeroReserve w * star (zeroReserve w) = 1 := by
  classical
  calc
    _ = ∑ w : ZMod 3, if w = 0 then (1 : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = 0 <;> simp [zeroReserve, h]
    _ = _ := by simp

private def input : Matrix (ZMod 3 × Bool) (ZMod 3 × Bool) ℂ :=
  fun i j => if i.1 = 2 ∧ j.1 = 2 then 1 else 0

private theorem marginal_all (i j : Bool) : referenceMarginal input i j = 1 := by
  classical
  simp [referenceMarginal, input]

-- The direction is subtract by 2, not add by 2.
example : wireAction false (2 : ZMod 3) (1, 0) = (2, 0) := by
  rw [wireAction_accept]
  decide

-- On a rejected outcome the old data is the other output, not erased by the gate.
example : wireAction true (2 : ZMod 3) (1, 0) = (0, 1) :=
  wireAction_reject _ _ _

-- The accepted entry keeps off-diagonal reference coherence.
example : output false 1 zeroReserve input (1, false) (1, true) = 1 := by
  rw [output_accept 1 zeroReserve input zeroReserve_unit]
  change input (2, false) (2, true) = _
  simp [input]

-- Rejection likewise preserves the reference marginal, not just its trace.
example : output true 1 zeroReserve input (0, false) (0, true) = 1 := by
  rw [output_reject, marginal_all]
  simp [reserveDensity, zeroReserve]

-- It cannot leave an occupied data sector in the kept block on rejection.
example : output true 1 zeroReserve input (2, false) (2, true) = 0 := by
  rw [output_reject, marginal_all]
  simp [reserveDensity, zeroReserve, show (2 : ZMod 3) ≠ 0 by decide]

-- The rejected branch is not discarded as a zero-probability postselection.
example : (output true 1 zeroReserve input).trace = input.trace :=
  trace_output true 1 zeroReserve zeroReserve_unit input

private def entangledInput : Matrix (ZMod 3 × Bool) (ZMod 3 × Bool) ℂ :=
  fun i j => if i.1 = (if i.2 then 2 else 1) ∧ j.1 = (if j.2 then 2 else 1) then 1 else 0

-- Cross-data/reference entries survive acceptance with the expected translation.
example : output false 1 zeroReserve entangledInput (0, false) (1, true) = 1 := by
  rw [output_accept 1 zeroReserve entangledInput zeroReserve_unit]
  change entangledInput (1, false) (2, true) = _
  simp [entangledInput]

-- After swapping, old-data distinguishability removes that entry from the
-- reference marginal. This is not a logical identity on arbitrary inputs.
example : output true 1 zeroReserve entangledInput (0, false) (0, true) = 0 := by
  rw [output_reject]
  have h : referenceMarginal entangledInput false true = 0 := by
    unfold referenceMarginal
    apply Finset.sum_eq_zero
    intro w _
    by_cases hw : w = 1
    · simp [entangledInput, hw, show (1 : ZMod 3) ≠ 2 by decide]
    · simp [entangledInput, hw]
  rw [h, mul_zero]
