/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.FinePrice
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Budget
import FTQCLean.Stabilizer.CheckCost.FourthRoot.SharpCap

/-!
# A two-sided integer price at a peak cap

Use `ρ` for the number of units saved from `3⌊√k⌋+1`.
The exact construction cost is within `20⌊B^(1/8)⌋ +
2ρ + 77` of any feasible premium under this cap.
Here `B = (1+3ρ)(⌊√k⌋-ρ)`. In particular the uncertainty at
any fixed positive saving is of order at most `k^(1/16)`.
-/

open StabCode.Work

namespace Symp.Checks.TripartiteLatin

variable {k t ρ e : ℕ}

theorem Balanced.at_floor (hk : 65536 * (ρ + 1) ≤ k.sqrt)
    (hq : ρ = 0 → 3 * k ≤ 3 * k.sqrt ^ 2 + 2 * k.sqrt) :
    Balanced k k.sqrt ρ :=
  ⟨exact_range (by omega), hk, fun he => by have := hq he; unfold quota; omega⟩

theorem Balanced.of_saving (h : Saving k t ρ) : Balanced k t ρ :=
  ⟨h.toRange, h.room, by have := h.positive; omega⟩

/-- Keep the square root and all lower-order charges integral. -/
structure FineWindow (k ρ e : ℕ) : Prop where
  size : 65536 * (ρ + 1) ≤ k.sqrt
  lower : 23 * k.sqrt + (peakDemand k ρ - 1).sqrt + 1 ≤ 3 * e + 48 + 10 * ρ
  upper : e ≤ finePrice k k.sqrt ρ

namespace FineWindow

theorem area (k ρ : ℕ) :
    batchArea k k.sqrt ρ = peakDemand k ρ + 21 * ρ ^ 2 + 70 * ρ := by
  have := Nat.sub_add_cancel (Nat.sqrt_le' k)
  unfold batchArea peakDemand
  omega

private theorem root (hk : 65536 * (ρ + 1) ≤ k.sqrt) :
    (batchArea k k.sqrt ρ).sqrt ≤ (peakDemand k ρ).sqrt + ρ := by
  have hl : 42 * (ρ + 1) * k.sqrt ≤ peakDemand k ρ := by
    unfold peakDemand
    exact (Nat.mul_le_mul_right _ (by omega : 42 * (ρ + 1) ≤ 56 + 42 * ρ)).trans
      (Nat.le_add_left _ _)
  have hp : 35 * (ρ + 1) ≤ (peakDemand k ρ).sqrt := by
    apply Nat.le_sqrt'.mpr
    nlinarith only [hl, Nat.mul_le_mul_left (42 * (ρ + 1)) hk,
      Nat.zero_le ρ, Nat.zero_le (ρ ^ 2)]
  apply Nat.le_of_lt_succ
  apply Nat.sqrt_lt'.mpr
  rw [area]
  nlinarith only [Nat.lt_succ_sqrt' (peakDemand k ρ), Nat.mul_le_mul_right ρ hp,
    Nat.zero_le ρ, Nat.zero_le (ρ ^ 2)]

theorem bid (hk : 65536 * (ρ + 1) ≤ k.sqrt) :
    3 * finePrice k k.sqrt ρ + 4 * ρ ≤ 23 * k.sqrt + (peakDemand k ρ).sqrt +
      60 * (span k.sqrt ρ).sqrt.sqrt.sqrt + 184 := by
  have := root hk
  unfold finePrice
  omega

theorem ceiling (u : ℕ) : u.sqrt ≤ (u - 1).sqrt + 1 := by
  have hh : u - 1 < ((u - 1).sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' _
  by_contra! hn
  have := Nat.pow_lt_pow_left hn (by decide : 2 ≠ 0)
  have := Nat.sqrt_le' u
  omega

variable (h : FineWindow k ρ e)
include h

theorem gap :
    finePrice k k.sqrt ρ ≤ e + 20 * (span k.sqrt ρ).sqrt.sqrt.sqrt + 2 * ρ + 77 := by
  have := h.lower
  have := bid h.size
  have := ceiling (peakDemand k ρ)
  omega

theorem price :
    3 * e + 4 * ρ ≤ 23 * k.sqrt + (peakDemand k ρ).sqrt +
      60 * (span k.sqrt ρ).sqrt.sqrt.sqrt + 184 := by
  have := bid h.size
  have := h.upper
  omega

end FineWindow

end Symp.Checks.TripartiteLatin
