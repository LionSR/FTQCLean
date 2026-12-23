/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.CompilerLog

/-!
# Polylogarithmic overhead in the original circuit parameters

The exponent is the sum of the source synthesis exponent and the
one-level resource exponent. The coefficient uses only fixed hardware
and synthesis constants.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

open PhysicalClock Program

namespace Entrance

variable {n a v : ℕ}

def overhead (w d b v : ℕ) (ε : ℝ) (n : ℕ) : ℝ :=
  n * (price w * ((b : ℝ) ^ 2 * coefficient w d ^ Real.logb 2 b)) *
    (digits v ε : ℝ) ^ ((d : ℝ) + Real.logb 2 b)

theorem overhead_bound (hm : m ≤ v * scale w d v ε)
    (ha : a ≤ n * scale w d v ε) (hp : 0 < ε) (hb : 1 ≤ b) :
    allowance 1 m (ε / 2 / 2) a b ≤ overhead w d b v ε n := by
  have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have hl : 0 ≤ logTarget m (ε / 2 / 2) := zero_le_one.trans (logTarget_ge _ _)
  have hd : 0 < (digits v ε : ℝ) := by exact_mod_cast digits_pos v ε
  have hc : 0 ≤ coefficient w d := zero_le_one.trans (coefficient_one _ _)
  have H := Real.rpow_le_rpow hl (log_bound hm hp)
    (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hb')
  have ha' : (a : ℝ) ≤ (n : ℝ) * (price w * (digits v ε : ℝ) ^ d) := by
    unfold scale at ha
    exact_mod_cast ha
  unfold allowance overhead
  rw [Nat.cast_one, one_add_one_eq_two]
  refine (mul_le_mul ha' (mul_le_mul_of_nonneg_left H (sq_nonneg _))
    (by positivity) (by positivity)).trans ?_
  rw [Real.mul_rpow hc hd.le, Real.rpow_add hd, Real.rpow_natCast]
  exact le_of_eq (by ring)

theorem flat_bound (w d v n : ℕ) (ε : ℝ) : n ≤ n * scale w d v ε :=
  Nat.le_mul_of_pos_right n ((price_pos w).trans_le (price_scale w d v ε))

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
