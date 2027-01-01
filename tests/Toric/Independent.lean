/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Toric.IndependentPauli

/-!
# Independent readout converse regressions

The same billion-round memory and readout bias as in ToricVoteSizing.
All decoder quantifiers below are over the complete raw record.
-/

open Toric Toric.Percolation Toric.Spacetime Toric.Spacetime.Erased

example : (1 / 15625 : ℝ) = 64 * (1 / 2 - 499 / 1000) ^ 2 := by norm_num

example : Sites.bound 15 (1 / 10) = 3 / 160 := by norm_num [Sites.bound]

example : width (1 / 15625) = 15625 := by norm_num [width]

-- Single sector, all decoders at any side of at least eight.
example {L : ℕ} (hL : 8 ≤ L) (d : Vote.Recovery L 1000000000) :
    21 / 40 ≤ Vote.failure (by omega) d (faultWeight (phenomRate (1 / 15625) (499 / 1000))) :=
  failure_ge_finite hL (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) d

-- Use only four of 64,000 available blocks for a small arithmetic proof.
example (D : Vote.PauliRecovery 15 1000000000) :
    937 / 1000 ≤ jointFailure (by decide) D
      (faultWeight (phenomRate (1 / 15625) (499 / 1000)))
      (faultWeight (phenomRate (1 / 15625) (499 / 1000))) := by
  have hw := windows_half (L := 15) (T := 1000000000) (M := 4)
    (p := 1 / 15625) (q := 499 / 1000) (by decide) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans ?_ (joint_failure_ge_independent (by decide) D hw hw)
  have he : Real.sqrt (Sites.bound 15 (1 / 10) ^ 4) = (3 / 160) ^ 2 := by
    rw [show Sites.bound 15 (1 / 10) = 3 / 160 by norm_num [Sites.bound],
      show (4 : ℕ) = 2 * 2 by decide, pow_mul,Real.sqrt_sq (by positivity)]
  rw [he]
  norm_num

-- A two-sided certificate for the best achievable data rate.
example : 1 / 10 ^ 10 ≤ maxIndependentRate (by decide : 2 ≤ 113) 1000000000
      (499 / 1000) (1 / 2 ^ 40) ∧
    maxIndependentRate (by decide : 2 ≤ 113) 1000000000 (499 / 1000) (1 / 2 ^ 40) ≤
      1 / 15625 := by
  have h := maxIndependentRate_bounds (L := 113) (T := 1000000000) (q := 499 / 1000)
    (ε := 1 / 2 ^ 40) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Vote.layers])
  exact ⟨le_trans (by norm_num [Vote.safeRate]) h.1, h.2.trans (by norm_num)⟩

-- Endpoints of the model, nearly random and exactly random readout.
example (d : Vote.Recovery 9 1000) :
    21 / 40 ≤ Vote.failure (by decide) d (faultWeight (phenomRate (1 / 1000) (1 / 2))) :=
  failure_ge_finite (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) d
