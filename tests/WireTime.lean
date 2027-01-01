/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.WireTime
import FTQCLean.FT.Readout.Bounds.HardwareEnvelope

/-!
# Wire-time regression tests

Smallest covered rank, one power-of-two boundary, seven holes,
and a uniform lower bound over every feasible readout plan.
-/

open PauliReadout StabCode

namespace WireTimeTests

example : wireTime 21845 16 16384 = 993954 ∧ wireSlope 21845 16 16384 = 5045 := by
  decide +kernel

example : wireTime 6148914691236517205 64 4611686018427387904 =
    1291272085159668613080 := by decide +kernel

example : wireTime 1398101 22 1048576 = 91739465 := by decide +kernel

theorem hp : PackedWeight 699048 21 524286 := by decide +kernel

example (V : ℕ) :
    (∃ A G T, Direct 699048 699027 A G T ∧ (699048 + A) * T ≤ V) ↔
       43264830 ≤ V := by
  rw [wireTime_iff hp (by decide), show wireTime 699048 21 524286 = 43264830 by decide +kernel]

example {A G T : ℕ} (h : Direct 699048 699027 A G T) :
    43264830 + (T - 34) * 124887 ≤ (699048 + A) * T := by
  have hh := wireTime_gap hp (by decide) h
  rwa [show wireTime 699048 21 524286 = 43264830 by decide +kernel,
    show firstClock 21 = 34 by decide +kernel,
    show wireSlope 699048 21 524286 = 124887 by decide +kernel] at hh

example {A G T : ℕ} (h : Direct 699048 699027 A G T) :
    (699048 + A) * T = 43264830 ↔ T = 34 ∧ A = 573447 := by
  have hh := wireTime_eq_iff hp (by decide) h
  rwa [show wireTime 699048 21 524286 = 43264830 by decide +kernel,
    show firstClock 21 = 34 by decide +kernel,
    show 21 * firstCopies 21 524286 = 573447 by decide +kernel] at hh

example : layersAt 21 524286 1 = 524286 ∧ roundedLayers 21 524286 1 = 524286 := by
  decide +kernel

end WireTimeTests
