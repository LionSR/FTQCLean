/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Reduced

/-!
# A smaller linear error for growing savings

Compared to the first fine budget, the leading linear allowance
in the gap drops from `2ρ` to less than `0.575ρ`. The term from
the panel decreases as well, since its effective width shrinks.
-/

open StabCode.Work

namespace Symp.Checks.TripartiteLatin

/-- Both ends of the price interval, keeping the squared
obstruction for conversions to other units. -/
structure ReducedWindow (k ρ e : ℕ) : Prop where
  saving : 1 ≤ ρ
  room : 65536 + 5500 * ρ ≤ k.sqrt
  baseline : 23 * k.sqrt ≤ 3 * e
  lower : peakDemand k ρ ≤
    7 * ρ ^ 2 + (3 * e + 40 + 9 * ρ + shiftCost k.sqrt ρ - 23 * k.sqrt) ^ 2
  upper : e ≤ reducedPrice k ρ

namespace ReducedWindow

variable {k ρ e : ℕ}

private theorem root_gap {d y : ℕ} (hρ : 1 ≤ ρ) (hd : 480 * ρ ≤ d)
    (hh : d ^ 2 ≤ 7 * ρ ^ 2 + y ^ 2) :
    137 * d ≤ 137 * y + ρ := by
  have hy : 479 * ρ ≤ y := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    nlinarith only [Nat.pow_le_pow_left hd 2, hh, Nat.zero_le (ρ ^ 2)]
  by_cases h : d ≤ y
  · omega
  apply Nat.le_of_mul_le_mul_left _ hρ
  have hx := mul_nonneg (by omega : 0 ≤ (d : ℤ) - y)
    (by omega : 0 ≤ (d : ℤ) + y - 959 * ρ)
  nlinarith only [hx, hh]

/-- A floor-root obstruction losing at most `ρ/132`
beyond the linear correction `9ρ`. -/
theorem floor_price (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt)
    (he : 23 * k.sqrt ≤ 3 * e)
    (hh : peakDemand k ρ ≤
      7 * ρ ^ 2 + (3 * e + 40 + 9 * ρ + shiftCost k.sqrt ρ - 23 * k.sqrt) ^ 2) :
    23 * k.sqrt + (peakDemand k ρ).sqrt ≤ 3 * e + 48 + 9 * ρ + ρ / 132 := by
  have := root_gap hρ (Offset.demand_root hk) ((Nat.sqrt_le' _).trans hh)
  have hs : 3666 * (3 * ρ ^ 2 / (2 * k.sqrt)) ≤ ρ := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * k.sqrt by omega)
    nlinarith only [Nat.mul_div_le (3 * ρ ^ 2) (2 * k.sqrt), Nat.mul_le_mul_right ρ hk,
      Nat.zero_le (ρ ^ 2), Nat.zero_le ρ]
  unfold shiftCost at *
  omega

theorem comparison (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt)
    (hl : 23 * k.sqrt + (peakDemand k ρ).sqrt ≤ 3 * e + 48 + 9 * ρ + ρ / 132) :
    reducedPrice k ρ ≤ e + 20 * (reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt + 81 + 23 * ρ / 40 := by
  have := Offset.price hρ hk
  have := Offset.small hk
  omega

variable (h : ReducedWindow k ρ e)
include h

theorem gap : reducedPrice k ρ ≤ e +
    20 * (reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt + 81 + 23 * ρ / 40 :=
  comparison h.saving h.room (floor_price h.saving h.room h.baseline h.lower)

/-- The premium falls below the leading square-root estimate
by at least `2ρ` once the linear term dominates the panel loss. -/
theorem saving_bounds (hs : 60 * (reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt + 194 ≤ ρ) :
    3 * e + 6 * ρ ≤ 23 * k.sqrt + (peakDemand k ρ).sqrt ∧
    23 * k.sqrt + (peakDemand k ρ).sqrt ≤ 3 * e + 48 + 9 * ρ + ρ / 132 := by
  have := Offset.price h.saving h.room
  have := Offset.small h.room
  have := h.upper
  exact ⟨by omega, floor_price h.saving h.room h.baseline h.lower⟩

end ReducedWindow

end Symp.Checks.TripartiteLatin
