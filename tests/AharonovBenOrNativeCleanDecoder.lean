/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.CleanDecoder

/-! Regression tests for the addressed clean decoder stack. -/

open Matrix
open scoped Matrix BigOperators
open FTQCLean.AharonovBenOr.NativeCleanStack

noncomputable section

private def phase : Matrix Bool Bool ℂ := fun i j =>
  if i = j then if i then Complex.I else 1 else 0

private def word (a b : Bool) : Bool × Bool → ℂ := Pi.single (a, b) 1

-- The two columns differ only in data. Their cross term retains the complex phase.
example : crossGram (gateStack phase (word true false))
    (gateStack phase (word false true)) (true, false) (false, true) = Complex.I := by
  simp [crossGram, gateStack, word, phase]

-- No data Fourier matrix may populate a different reference label.
example : gateStack phase (word true false) ((true, true), ()) = 0 := by
  simp [gateStack, word, phase]

private theorem phase_complete : phaseᴴ * phase = 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, phase,
      Matrix.conjTranspose_apply, Complex.I_mul_I]

example (u v : Bool × Bool → ℂ) :
    (crossGram (gateStack phase u) (gateStack phase v)).trace = (dyad u v).trace :=
  gateStack_trace phase phase_complete u v

example (u v : Bool × Bool → ℂ) :
    let M := bindStack (gateStack phase) (gateStack phase)
    (crossGram (M u) (M v)).trace = (dyad u v).trace := by
  dsimp only
  rw [bindStack_trace _ _ (gateStack_trace phase phase_complete)]
  exact gateStack_trace phase phase_complete u v

-- Relative phase distinguishes chronological composition from dephasing.
example :
    let M := bindStack (gateStack phase) (gateStack phase)
    crossGram (M (word true false)) (M (word false true))
      (true, false) (false, true) = -1 := by
  simp [bindStack, crossGram, gateStack, word, phase,
    Complex.I_mul_I]
