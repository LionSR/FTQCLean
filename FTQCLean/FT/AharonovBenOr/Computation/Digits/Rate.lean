/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Digits.Replay
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.Backend

/-!
# Calibrate the hardware to the charged strength
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {L R : Reader G S m}

def accuracyIndex (m w : ℕ) := w * m + w * m + 1

theorem limit_strength (m w : ℕ) :
    SignedClock.limit (accuracyIndex m w) ≤ strength m w := by
  rw [accuracyIndex, strength, SignedClock.limit, SignedClock.limit, pow_succ,
    pow_add, div_pow, one_pow]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [sq_nonneg ((4 : ℝ) ^ (w * m))]

theorem calibrated (Y : JointBackend G H (accuracyIndex m w)) :
    Y.slots * Y.threshold + jointLimit (accuracyIndex m w) / 4 ≤ strength m w := by
  let a := accuracyIndex m w
  have h : Y.threshold * (Y.slots + 1) = jointLimit a - 2 * (jointLimit a / 4) :=
    div_mul_cancel₀ _ (by positivity)
  have hc : jointLimit a ≤ strength m w := (min_le_right _ _).trans (limit_strength _ _)
  change _ + jointLimit a / 4 ≤ _
  linarith [Y.positive, jointLimit_pos a]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
