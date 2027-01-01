/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.FastWindow

/-!
# Separating adjacent deadlines

Reducing the deadline from `3t-m` to `3t-m-1` increases `D` by
`42t`. As long as `56⁴(m+2)³ ≤ t`, this absorbs the full error
in the batched price and in the converse. This yields an interval
of prices with exact resource minima for each of the first
order-`k^(1/6)` deadlines.
-/

open StabCode.Work

namespace Symp.Checks.TripartiteLatin.FastWindow

variable {k m : ℕ}

theorem room_of_cube (hk : 56 ^ 4 * (m + 2) ^ 3 ≤ k.sqrt) :
    65536 * (m + 1 + 2) ≤ k.sqrt := by
  have := Nat.le_self_pow (by decide : 3 ≠ 0) (m + 2)
  omega

private theorem scale (hk : 56 ^ 4 * (m + 2) ^ 3 ≤ k.sqrt) :
    56 * (m + 2) ≤ ((m + 2) * k.sqrt).sqrt.sqrt := by
  apply Nat.le_sqrt'.mpr
  apply Nat.le_sqrt'.mpr
  nlinarith only [Nat.mul_le_mul_left (m + 2) hk]

private theorem roots {p : ℕ} (hp : ((m + 2) * k.sqrt).sqrt.sqrt = p) (ht : 112 ≤ p) :
    (fastDemand k m).sqrt ≤ 11 * p ^ 2 ∧
    3 * (span k.sqrt (m + 1)).sqrt.sqrt ≤ 4 * (p + 1) := by
  have hl : (m + 2) * k.sqrt < (p + 1) ^ 4 := by
    have h : ((m + 2) * k.sqrt).sqrt < (p + 1) ^ 2 := hp ▸ Nat.lt_succ_sqrt' _
    have := Nat.lt_succ_sqrt' ((m + 2) * k.sqrt)
    nlinarith only [this, Nat.pow_le_pow_left (show ((m + 2) * k.sqrt).sqrt + 1 ≤
      (p + 1) ^ 2 by omega) 2]
  constructor
  · have hd : fastDemand k m ≤ 112 * ((m + 2) * k.sqrt) := by
      rw [← mul_assoc]
      exact (fastDemand_bounds k m).2.trans (Nat.mul_le_mul_right _ (by omega))
    have hw : 48 * (p + 1) ^ 2 ≤ 49 * p ^ 2 := by
      nlinarith only [ht, Nat.mul_le_mul_right p ht]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    nlinarith only [Nat.sqrt_le' (fastDemand k m), hd, hl, Nat.pow_le_pow_left hw 2,
      Nat.zero_le (p ^ 4)]
  let b := span k.sqrt (m + 1)
  have hb : b ≤ 3 * ((m + 2) * k.sqrt) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
  have hn : b.sqrt.sqrt ^ 4 ≤ b :=
    calc
      _ = (b.sqrt.sqrt ^ 2) ^ 2 := by ring
      _ ≤ b.sqrt ^ 2 := Nat.pow_le_pow_left (Nat.sqrt_le' _) _
      _ ≤ b := Nat.sqrt_le' b
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Nat.zero_le _)
  change (3 * b.sqrt.sqrt) ^ 4 ≤ _
  nlinarith only [hb, hl, hn, Nat.zero_le ((p + 1) ^ 4)]

private theorem next (hk : 56 ^ 4 * (m + 2) ^ 3 ≤ k.sqrt) :
    let p := ((m + 2) * k.sqrt).sqrt.sqrt
    ((fastDemand k m).sqrt + 102 * p) ^ 2 < fastDemand k (m + 1) := by
  intro p
  have ht : 56 * (m + 2) ≤ p := scale hk
  have hs : p ^ 4 ≤ (m + 2) * k.sqrt := by
    rw [show p ^ 4 = (p ^ 2) ^ 2 by ring]
    exact (Nat.pow_le_pow_left (Nat.sqrt_le' _) 2).trans (Nat.sqrt_le' _)
  have he : 56 * p ^ 3 ≤ k.sqrt := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < m + 2)
    nlinarith only [hs, Nat.mul_le_mul_right (p ^ 3) ht]
  have hv : fastDemand k (m + 1) = fastDemand k m + 42 * k.sqrt := by
    unfold fastDemand
    ring
  have hd : (fastDemand k m).sqrt ≤ 11 * p ^ 2 := (roots (m := m) (k := k) rfl
    (show 112 ≤ p by omega)).1
  have hu : 112 ≤ p := by omega
  nlinarith only [Nat.sqrt_le' (fastDemand k m), hv, he, Nat.mul_le_mul_right p hd,
    Nat.mul_le_mul_right (p ^ 2) hu, Nat.pow_le_pow_left hu 2]

/-- The sufficient price is strictly below the necessary
price for any one-resource improvement. -/
theorem separation (hk : 56 ^ 4 * (m + 2) ^ 3 ≤ k.sqrt) :
    3 * batchPrice k k.sqrt (m + 1) + 58 + 10 * (m + 1) <
      23 * k.sqrt + (fastDemand k (m + 1) - 1).sqrt + 1 := by
  let p := ((m + 2) * k.sqrt).sqrt.sqrt
  have ht : 56 * (m + 2) ≤ p := scale hk
  have hx : (fastDemand k m).sqrt + 102 * p ≤ (fastDemand k (m + 1) - 1).sqrt :=
    Nat.le_sqrt'.mpr (Nat.le_sub_one_of_lt (next hk))
  have := (roots (m := m) (k := k) rfl (show 112 ≤ p by omega)).2
  have := root k m
  have := room_of_cube hk
  unfold batchPrice
  omega

end Symp.Checks.TripartiteLatin.FastWindow
