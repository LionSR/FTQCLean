/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerPrecision

/-!
# A common resource factor for all source substitutions

The depth calculation uses the volume after substitution. The
source itself remains the argument of the final logarithm.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section


variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

open PhysicalClock Program

namespace Entrance

def digits (v : ℕ) (ε : ℝ) : ℕ := bits (tolerance v ε)

def price (w : ℕ) : ℕ := 7 * (w + w * w) + 1

def scale (w d v : ℕ) (ε : ℝ) := price w * digits v ε ^ d

variable {v : ℕ}

theorem digits_pos (v : ℕ) (ε : ℝ) : 0 < digits v ε := bits_pos _

theorem digits_one (v : ℕ) (ε : ℝ) : 1 ≤ (digits v ε : ℝ) := by
  exact_mod_cast digits_pos v ε

theorem digits_log (hp : 0 < ε) :
    Real.log (((v : ℝ) + 1) / ε) ≤ (digits v ε : ℝ) := by
  have h : (v : ℝ) + 1 > 0 := by positivity
  have hu : ((v : ℝ) + 1) / ε ≤ 2 / tolerance v ε := by
    rw [div_le_div_iff₀ hp (tolerance_pos _ hp)]
    calc
      _ ≤ ((v : ℝ) + 1) * (ε / (v + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) h.le
      _ = ε := mul_div_cancel₀ _ h.ne'
      _ ≤ _ := by linarith
  exact (Real.log_le_log (by positivity) hu).trans
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _)))

theorem price_pos (w : ℕ) : 0 < price w := Nat.succ_pos _

theorem price_scale (w d v : ℕ) (ε : ℝ) : price w ≤ scale w d v ε :=
  Nat.le_mul_of_pos_right _ (pow_pos (digits_pos _ _) _)

theorem width_scale (w d v : ℕ) (ε : ℝ) : w ≤ scale w d v ε :=
  le_trans (show w ≤ price w by unfold price; omega) (price_scale _ _ _ _)

theorem period_scale (w d v : ℕ) (ε : ℝ) :
    period w d v ε ≤ scale w d v ε :=
  Nat.mul_le_mul_right (digits v ε ^ d) (show w ≤ price w by unfold price; omega)

theorem factor_scale (w d v : ℕ) (ε : ℝ) :
    7 * factor w d v ε ≤ scale w d v ε := by
  change 7 * (w * digits v ε ^ d + w * digits v ε ^ d * w) ≤ _
  unfold scale price
  apply le_of_eq_of_le (b := 7 * (w + w * w) * digits v ε ^ d) (by ring)
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem scale_bound {n : ℕ} (h : n ≤ v * factor w d v ε) :
    7 * n ≤ v * scale w d v ε := by
  calc
    _ ≤ 7 * (v * factor w d v ε) := Nat.mul_le_mul_left 7 h
    _ = v * (7 * factor w d v ε) := by ring
    _ ≤ _ := Nat.mul_le_mul_left v (factor_scale _ _ _ _)

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
