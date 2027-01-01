/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Leakage.Collapse
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Distance-independent leakage limits

One leak per million wire-rounds in expectation. The decoder knows
which wires leaked and when. The assignments are those of
`Toric.Extraction.Leakage.Idle`.
-/

open Toric Toric.Extraction Toric.Extraction.Leakage

example {L : ℕ} (hL : 2 ≤ L) (D : Finset (Mech L 693148) → Idle.Decoder L) :
    15 / 32 ≤ Idle.informedFailure le_rfl (by decide : 1 ≤ 693148) hL (1 / 10 ^ 6) D := by
  apply Idle.failure_ge_of_log_two _ _ _ _ (by norm_num) (by norm_num)
  linarith [Real.log_two_lt_d9]

private theorem duration : Real.log 6 ≤ (1791760 : ℕ) * ((1 : ℝ) / 10 ^ 6) := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

example {L : ℕ} (hL : 2 ≤ L) (D : Finset (Mech L 1791760) → Idle.Decoder L) :
    5 / 8 ≤ Idle.informedFailure le_rfl (by decide : 1 ≤ 1791760) hL (1 / 10 ^ 6) D :=
  Idle.failure_ge_of_log_six _ _ _ _ (by norm_num) (by norm_num) duration

example (D : Finset (Mech 32 1791760) → Idle.Decoder 32) :
    0.937499995 ≤ Idle.informedFailure le_rfl (by decide : 1 ≤ 1791760)
      (by decide) (1 / 10 ^ 6) D := by
  refine le_trans ?_ (Idle.failure_ge_of_survival_le _ _ _ _ (by norm_num) (by norm_num)
    (Idle.survival_le (by norm_num) (by norm_num) duration) (by norm_num))
  rw [Idle.bound_sixth]
  norm_num

-- Bounded lifetime. Only a final window of 693,148 rounds is needed.
example {L : ℕ} (hL : 2 ≤ L) (D : Finset (Mech L 10000000) → Idle.Decoder L) :
    15 / 32 ≤ Idle.informedFailure (by decide : 693148 ≤ 10000000)
      (by decide) hL (1 / 10 ^ 6) D := by
  apply Idle.failure_ge_of_log_two _ _ _ _ (by norm_num) (by norm_num)
  linarith [Real.log_two_lt_d9]

example {L : ℕ} (ω : Idle.Sample L 10000000) :
    Mechanism.Explains (footprint 693148)
      (Idle.assignment (by decide : 693148 ≤ 10000000) (by decide) ω) ω.1 :=
  Idle.explains _ _ le_rfl _
