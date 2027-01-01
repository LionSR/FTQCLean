/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.CircuitSizing
import FTQCLean.FT.Surface.FowlerCircuit.ResetOperatingPoints
import FTQCLean.FT.Surface.FowlerCircuit.Repeated.OperatingPoints

/-!
# One million rounds, target 2⁻⁴⁰, in either logical basis

The first four examples are statements about physical output laws
at error probability `p = 1/1000`. The distances are minimal for the
respective exponential tests at the listed bases.
-/

open ComposableFT FowlerCircuit FowlerCircuit.Sizing

variable (b : CheckBasis)

example : tvDist (memoryLaw (1 / 1000) (1 / 1000)
    (eightStepBlossomDecoder b 128 999999)) (pointDistOn (some 0)) ≤ 1 / 2 ^ 40 :=
  (show Fits 73 50 999999 40 129 by decide +kernel).eightStep (by decide) (by decide)
    (eightStep_per_mille b) (by norm_num) (by norm_num) (by norm_num)

example : tvDist (memoryLaw (1 / 1000) 0 (sixStepBlossomDecoder b 64 999999))
    (pointDistOn (some 0)) ≤ 1 / 2 ^ 40 :=
  (show Fits 211 100 999999 40 65 by decide +kernel).sixStep (by decide) (by decide)
    (sixStep_per_mille b) (by norm_num) (by norm_num) (by norm_num)

example : tvDist (repeatedLaw (standardRates (1 / 1000)) ∅
    (repeatedWeightedBlossomDecoder b 56 999999)) (pointDistOn (some 0)) ≤ 1 / 2 ^ 40 :=
  (show Fits 233 100 999999 40 57 by decide +kernel).standard (by decide) (by decide)
    (standard_per_mille b) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example {e : OpRates} (hg : e.gate ≤ 1 / 1000) (hi : e.idle ≤ 1 / 1000)
    (hM : e.project + e.misread ≤ 1 / 1000) (hP : e.prep ≤ 1 / 1000)
    (he : e.IsValid) (S : Finset (RepeatedReport b 83 999999)) :
    tvDist (repeatedLaw e S (repeatedMisreportBlossomDecoder b 83 999999 S))
      (pointDistOn (some 0)) ≤ 1 / 2 ^ 40 :=
  (show Fits 89 50 999999 40 84 by decide +kernel).misreport (by decide) (by decide)
    (misreport_per_mille b) (by norm_num) (by simpa using hg) (by simpa using hi)
    (by simpa using hM) (by simpa using hP) he S

/-! Minimum distances at one per mille, at the two older reset cutoffs,
at the two improved cutoffs, and at `p = 1/5000`. -/

example : distance 73 50 999999 40 (by decide) (by decide) = 129 :=
  distance_eq _ _ (by decide +kernel) (by decide +kernel)

example : distance 211 100 999999 40 (by decide) (by decide) = 65 :=
  distance_eq _ _ (by decide +kernel) (by decide +kernel)

example : distance 233 100 999999 40 (by decide) (by decide) = 57 :=
  distance_eq _ _ (by decide +kernel) (by decide +kernel)

example : distance 89 50 999999 40 (by decide) (by decide) = 84 :=
  distance_eq _ _ (by decide +kernel) (by decide +kernel)

example : distance 13 10 999999 40 (by decide) (by decide) = 188 :=
  distance_eq _ _ (by decide +kernel) (by decide +kernel)

example : distance 131 100 999999 40 (by decide) (by decide) = 182 :=
  distance_eq _ _ (by decide +kernel) (by decide +kernel)

example : distance 103 100 999999 40 (by decide) (by decide) = 1736 :=
  distance_eq _ _ (by decide +kernel) (by decide +kernel)

example : distance 4 1 999999 40 (by decide) (by decide) = 35 :=
  distance_eq _ _ (by decide +kernel) (by decide +kernel)

example : distance 47 10 999999 40 (by decide) (by decide) = 31 :=
  distance_eq _ _ (by decide +kernel) (by decide +kernel)

example : positions 129 = 66049 ∧ positions 65 = 16641 ∧ positions 57 = 12769 ∧
    positions 84 = 27889 ∧ positions 35 = 4761 ∧ positions 31 = 3721 := by
  decide +kernel

example : Fintype.card (Qubit 128 999999) = 33024033025 := by
  rw [card_qubit]
  decide +kernel
