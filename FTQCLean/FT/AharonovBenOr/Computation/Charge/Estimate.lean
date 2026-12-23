/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Address
import FTQCLean.FT.AharonovBenOr.Foundation.SignedOutput

/-!
# The signed estimate on occupied physical locations including padding
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open SignedClock PhysicalClock RecordChronology

variable {N : Type} {δ : ℝ}

variable [DecidableEq J] [Fintype J] [DecidableEq I] [Fintype I]
    {H : Finset J} [AddCommGroup N] {g : Gauge N} {W : Finset I → N}

def strength (m w : ℕ) := limit (w * m) ^ 2

def amount (m w r v : ℕ) := (1 + rate (w * m) 1 (limit (w * m)) r) ^ v - 1

theorem strength_pos (m w : ℕ) : 0 < strength m w := pow_pos (limit_pos _) _

theorem strength_le (m w : ℕ) : strength m w ≤ 1 :=
  pow_le_one₀ (limit_pos _).le (limit_le _)

theorem Chain.estimate (c : Chain m w r H) (wire : J × Address m r → Option I)
    (hw : ReuseLE wire 1) (h : SignedClock.Bounded g W 1 (strength m w)) :
    g.size (∑ F with (c.coarse wire F).Nonempty, W F) ≤ amount m w r (Fintype.card J) := by
  have hδ := (limit_pos (w * m)).le
  have h₁ := limit_le (w * m)
  have ht := SignedClock.Bounded.pull wire hw zero_le_one
    (strength_pos m w).le (strength_le _ _) (g := g) (W := W) (by rwa [pow_one])
  have hg : 4 ^ (w * m) * limit (w * m) ^ 1 ≤ 1 :=
    (limit_gain _ (show 0 < 1 by decide)).trans (by norm_num)
  have hp := c.bound g _ _ hδ h₁ hg ht
  have hr := rate_bounds hδ h₁ hg r
  have hh := (hp.bound hr.1 hr.2).nonempty
  rw [push_sum, push_sum, mul_one] at hh
  exact hh

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
