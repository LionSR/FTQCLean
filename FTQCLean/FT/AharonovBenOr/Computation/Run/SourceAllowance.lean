/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.SourceVolume

/-!
# Polynomial bounds in the logarithm of the original circuit volume
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open PhysicalClock

variable {ε : ℝ} {p : ℕ} {W : Target.SetUp Q}

theorem allowance_one (hk : 0 < k) (hb : 1 ≤ b) (a n : ℕ) (ε : ℝ) :
    allowance k n ε a b ≤ allowance 1 n ε a b := by
  unfold allowance
  rw [Nat.cast_one, one_add_one_eq_two]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.rpow_le_rpow_of_exponent_le (logTarget_ge _ _)
  have hk' : (2 : ℝ) ≤ k + 1 := by exact_mod_cast (show 2 ≤ k + 1 by omega)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  exact div_le_div_of_nonneg_left (Real.log_nonneg hb') (Real.log_pos (by norm_num))
    (Real.log_le_log (by norm_num) hk')

open Entrance

theorem native_charge (u : Net (Target.alphabet W).clocked J A B)
    (hk : 0 < k) (hε : 0 < ε) (hb : 1 ≤ b)
    {a n : ℕ} (ha : a ≤ n * scale (maxPorts W) 0 u.events.length (min ε 1)) :
    allowance k (Release.volume u) (min ε 1 / 2 / 2) a b ≤
      n * (charge (maxPorts W) 0 b 1).cost u.events.length ε := by
  refine (allowance_one hk hb _ _ _).trans ?_
  have hs := overhead_bound (native_volume u (min ε 1)) ha (lt_min hε zero_lt_one) hb
  have ht := absorb u.events_pos hε (maxPorts W) 0 b 1 n
  rw [Nat.cast_one, mul_one] at ht
  exact hs.trans ht

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
