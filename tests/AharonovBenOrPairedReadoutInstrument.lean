/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.DestructiveReadout

/-!
A two-label response isolated from the readout circuitry: equal norm
and proportional per-label amplitudes alone do not preserve outcomes.
-/

open Matrix

private def input : Bool → ℂ := fun _ => 1

private def output : Bool → ℂ := fun q => if q then 1 + Complex.I else 0

private def scale : Bool → ℂ := fun q => if q then 1 + Complex.I else 0

example (q : Bool) : output q = scale q * input q := by
  simp [input, output, scale]

example : (∑ q : Bool, output q * star (output q)) =
    ∑ q : Bool, input q * star (input q) := by
  norm_num [output, input, mul_add, add_mul, Complex.I_mul_I]

example : output false * star (output false) ≠ input false * star (input false) := by
  simp [output, input]
