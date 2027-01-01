/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.SmallThreshold
import FTQCLean.FT.Surface.FowlerCircuit.CircuitSizing
import FTQCLean.FT.Surface.FowlerCircuit.UnitScaling

/-!
# Reducing decoder size

One million rounds, TV target `2^(-40)`. The six-step schedule uses
the same distance 65 at 0.001 with costs 3–4 and with costs 12–16.
At lower rates ordinary blossom suffices for small patches.
-/

open ComposableFT FowlerCircuit FowlerCircuit.Sizing

variable (b : CheckBasis)

example : tvDist (memoryLaw (1 / 1000) (1 / 1000)
    (shortBlossomDecoder b 140 999999)) (pointDistOn (some 0)) ≤ 1 / 2 ^ 40 :=
  (short_firstPassage (short_eightStep_per_mille b) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by decide)).trans
      ((show Fits 707 500 999999 40 141 by decide +kernel).envelope
        (by decide) (by decide) (by norm_num))

example : tvDist (memoryLaw (1 / 1000) 0 (shortBlossomDecoder b 64 999999))
    (pointDistOn (some 0)) ≤ 1 / 2 ^ 40 :=
  (short_firstPassage (short_sixStep_per_mille b) (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by decide)).trans
      ((show Fits 211 100 999999 40 65 by decide +kernel).envelope
        (by decide) (by decide) (by norm_num))

example : tvDist (memoryLaw (1 / 1000) 0 (blossomDecoder b 79 999999))
    (pointDistOn (some 0)) ≤ 1 / 2 ^ 40 :=
  (unit_firstPassage (unit_sixStep_per_mille b) (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by decide)).trans
      ((show Fits 46 25 999999 40 80 by decide +kernel).envelope
        (by decide) (by decide) (by norm_num))

example : tvDist (memoryLaw (1 / 10000) (1 / 10000) (blossomDecoder b 22 999999))
    (pointDistOn (some 0)) ≤ 1 / 2 ^ 40 :=
  unit_tvDist_of_bits (a := 3) (by decide) (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by decide) (by decide +kernel)

example : tvDist (memoryLaw (1 / 100000) (1 / 100000) (blossomDecoder b 13 999999))
    (pointDistOn (some 0)) ≤ 1 / 2 ^ 40 :=
  unit_tvDist_of_bits (a := 5) (by decide) (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by decide) (by decide +kernel)

example : distance 707 500 999999 40 (by decide) (by decide) = 141 :=
  distance_eq _ _ (by decide +kernel) (by decide +kernel)

example : distance 46 25 999999 40 (by decide) (by decide) = 80 :=
  distance_eq _ _ (by decide +kernel) (by decide +kernel)

example : positions 141 = 78961 ∧ positions 80 = 25281 ∧
    positions 23 = 2025 ∧ positions 14 = 729 := by decide +kernel
