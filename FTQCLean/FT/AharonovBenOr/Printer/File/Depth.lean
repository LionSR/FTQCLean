/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Window
import FTQCLean.FT.AharonovBenOr.Network.Basis.Volume

/-!
# Agreement with the depth of the checked threshold theorem
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {c k v w d b n : ℕ} {ε : ℝ}

open PhysicalClock

theorem level_exact {x : ℝ} (hl : 2 ^ n < x) (hu : x ≤ 2 * 2 ^ n) :
    targetLevel 1 x = n + 2 := by
  have hp : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h₁ := Real.log_lt_log (by positivity) hl
  have h₂ := Real.log_le_log ((by positivity : 0 < (2 : ℝ) ^ n).trans hl) hu
  rw [Real.log_pow] at h₁
  rw [← pow_succ', Real.log_pow] at h₂
  have he : ⌈Real.logb 2 x⌉₊ = n + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _), show n.succ - 1 = n from rfl,
      Real.logb, lt_div_iff₀ hp, div_le_iff₀ hp]
    exact ⟨h₁, h₂⟩
  rw [targetLevel, Nat.cast_one, one_add_one_eq_two, he]

theorem depth_exact (hc : c = installation w d)
    (hb : b ≤ v * (Entrance.price w * (scale c k v + 1) ^ d)) :
    rounds c k v = depth 1 b (reserve c k v / 2 / 2) := by
  obtain ⟨hl, hu⟩ := target_window hc hb
  rw [scale, Nat.cast_pow, Nat.cast_ofNat] at hl hu
  exact (level_exact hl hu).symm

variable {Q A B : Ports} {G H : Alphabet Q} {J : Type}

theorem translated_depth {X : Type} [Fintype X]
    {u : Net G J A B} {z : Net H X A B} (hs : Entrance.Small H)
    (h : Entrance.Translation u z w d (reserve (installation w d) k u.events.length)) :
    rounds (installation w d) k u.events.length =
      depth 1 (Entrance.volume z)
        (reserve (installation w d) k u.events.length / 2 / 2) :=
  depth_exact rfl ((Entrance.volume_bound hs z).trans (reserve_volume h.size))

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
