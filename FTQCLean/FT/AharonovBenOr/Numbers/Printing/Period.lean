/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Seven

/-!
# Matching the library period in the noisy reduction

The requested local precision has one fewer bit than the unitary
request since each cell includes the channel conversion factor.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open Entrance Program

def localBits (v : ℕ) (ε : ℝ) := request (tolerance v ε) - 1

def work (w d : ℕ) := w * 2 ^ d

theorem work_le (w d : ℕ) : w ≤ work w d := Nat.le_mul_of_pos_right _ (by positivity)

theorem bits_eq (v : ℕ) (ε : ℝ) : localBits v ε + 1 = 2 * digits v ε := by
  have := digits_pos v ε
  change 2 * digits v ε - 1 + 1 = _
  omega

theorem bits_bound {v : ℕ} {ε : ℝ} (hv : 0 < v) (hp : 0 < ε) :
    ((localBits v (min ε 1) : ℕ) : ℝ) ≤ 14 * logSize v ε := by
  have h := congrArg (fun i : ℕ => (i : ℝ)) (bits_eq v (min ε 1))
  push_cast at h
  linarith [digits_scale hv hp]

theorem local_error (v : ℕ) {ε : ℝ} (hp : 0 < ε) :
    (v : ℝ) * FinitePrecision.radius (localBits v ε) ≤ ε := by
  apply le_trans _ (tolerance_error v hp)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h := request_bound (tolerance_pos v hp)
  change 2 * FinitePrecision.radius (2 * digits v ε) ≤ _ at h
  rw [← bits_eq, radius_step] at h
  linarith

theorem local_clock (w d v : ℕ) (ε : ℝ) :
    clock w d (localBits v ε) = period (work w d) d v ε := by
  rw [clock, bits_eq, Nat.mul_pow, ← Nat.mul_assoc]
  rfl

theorem local_size (w d v : ℕ) (ε : ℝ) :
    Script.slots w (clock w d (localBits v ε)) ≤ factor (work w d) d v ε := by
  rw [local_clock]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (work_le _ _)) _

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
