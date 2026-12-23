/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Execute
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Charge

/-!
# Dominate every recursion factor by a single polylogarithm
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Target Seam

def radix (Z : Installation W S H) :=
  1 + Fintype.card S + Z.code.slots + max Z.code.width Z.code.reader.body.space +
    (Z.code.period + Z.code.reader.body.ticks)

def multiplier (Z : Installation W S H) (k w d n r : ℕ) (ε : ℝ) :=
  scale k w d n ε * radix Z ^ r

theorem radix_pos (Z : Installation W S H) : 1 ≤ radix Z := by
  unfold radix
  omega

theorem scale_pos (k w d n : ℕ) (ε : ℝ) : 1 ≤ scale k w d n ε :=
  (Entrance.price_pos w).trans_le (Entrance.price_scale _ _ _ _)

theorem multiplier_pos (Z : Installation W S H) (k w d n r : ℕ) (ε : ℝ) :
    1 ≤ multiplier Z k w d n r ε :=
  Nat.mul_pos (scale_pos _ _ _ _ _) (pow_pos (radix_pos Z) _)

theorem dominates (Z : Installation W S H) (k w d n r : ℕ) (ε : ℝ)
    {b a : ℕ} (ha : a ≤ scale k w d n ε) (hb : b ≤ radix Z) :
    a * b ^ r ≤ multiplier Z k w d n r ε :=
  Nat.mul_le_mul ha (Nat.pow_le_pow_left hb r)

theorem multiplier_polylog (Z : Installation W S H) (hv : s ≤ volume k n * scale k w d n ε)
    (hn : 0 < n) (he : 0 < ε) :
    (multiplier Z k w d n (depth 1 s (precision ε)) ε : ℝ) ≤
      (Entrance.charge w d (radix Z) 1).cost (volume k n) ε := by
  have hp := radix_pos Z
  have ht := resource_at_depth s Nat.one_pos (precision ε) (scale k w d n ε) (radix Z) hp
  have ha : scale k w d n ε ≤ 1 * Entrance.scale w d (volume k n) (min ε 1) :=
    (Nat.one_mul _).symm.le
  have hh := Entrance.overhead_bound hv ha (lt_min he zero_lt_one) hp
  have hu := Entrance.absorb (Nat.mul_pos hn (show 0 < multiple k by unfold multiple; omega))
    he w d (radix Z) 1 1
  rw [Nat.cast_one, mul_one, one_mul] at hu
  exact ht.trans (hh.trans hu)

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
