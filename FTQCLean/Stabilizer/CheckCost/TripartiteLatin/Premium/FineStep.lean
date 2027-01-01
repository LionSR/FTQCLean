/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.FineWindow

/-!
# Strict separation of successive peak caps

One fewer unit adds `42t` to the demand. With the smaller
rounding loss we only need `t ≥ 65536(ρ+2)²` and `t ≥ 49(ρ+2)³`
to separate the two integer prices. A direct test using the
actual roots can certify smaller instances.
-/

open StabCode.Work

namespace Symp.Checks.TripartiteLatin.FineWindow

/-- The combined error from the construction and the next
lower bound, in units of three times the price. -/
def loss (k ρ : ℕ) := 60 * (span k.sqrt ρ).sqrt.sqrt.sqrt + (242 + 6 * ρ)

variable {k ρ : ℕ}

theorem step_test (hk : 65536 * (ρ + 1) ≤ k.sqrt)
    (hs : loss k ρ * (2 * (peakDemand k ρ).sqrt + loss k ρ) < 42 * k.sqrt) :
    3 * finePrice k k.sqrt ρ + 48 + 10 * (ρ + 1) <
      23 * k.sqrt + (peakDemand k (ρ + 1) - 1).sqrt + 1 := by
  have he : peakDemand k (ρ + 1) = peakDemand k ρ + 42 * k.sqrt := by
    unfold peakDemand
    ring
  have hh : (peakDemand k ρ).sqrt + loss k ρ ≤ (peakDemand k (ρ + 1) - 1).sqrt := by
    apply Nat.le_sqrt'.mpr
    apply Nat.le_sub_one_of_lt
    nlinarith only [he, hs, Nat.sqrt_le' (peakDemand k ρ)]
  have := bid hk
  unfold loss at hh
  omega

private theorem width {t u : ℕ} (hu : 2 ≤ u) (ht : 65536 * u ^ 2 ≤ t) :
    u * (60 * (3 * u * t).sqrt.sqrt.sqrt) ^ 2 ≤ t := by
  let p := (3 * u * t).sqrt.sqrt.sqrt
  have hp : p ^ 8 ≤ 3 * u * t := by
    rw [show p ^ 8 = ((p ^ 2) ^ 2) ^ 2 by ring]
    exact (Nat.pow_le_pow_left ((Nat.pow_le_pow_left (Nat.sqrt_le' _) 2).trans
      (Nat.sqrt_le' _)) 2).trans (Nat.sqrt_le' _)
  have h₁ : 3 * 60 ^ 8 * u ^ 5 ≤ t ^ 3 := by
    nlinarith only [Nat.pow_le_pow_left ht 3, Nat.mul_le_mul_left (u ^ 5) hu,
      Nat.zero_le (u ^ 5)]
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Nat.zero_le _)
  change (u * (60 * p) ^ 2) ^ 4 ≤ _
  nlinarith only [Nat.mul_le_mul_left (60 ^ 8 * u ^ 4) hp, Nat.mul_le_mul_right t h₁]

private theorem fixed_cost {t u : ℕ} (hu : 2 ≤ u)
    (ht : 65536 * u ^ 2 ≤ t) (hr : 49 * u ^ 3 ≤ t) :
    u * (230 + 6 * u) ^ 2 ≤ t := by
  rcases le_total 230 u with h | h
  · have he : 230 + 6 * u ≤ 7 * u := by omega
    nlinarith only [hr, Nat.mul_le_mul_left u (Nat.pow_le_pow_left he 2)]
  have hh : (230 + 6 * u) ^ 2 ≤ 65536 * u := by
    nlinarith only [hu, Nat.mul_le_mul_right u h]
  nlinarith only [ht, Nat.mul_le_mul_left u hh]

private theorem combined (ht : 65536 * (ρ + 2) ^ 2 ≤ k.sqrt)
    (hr : 49 * (ρ + 2) ^ 3 ≤ k.sqrt) :
    (ρ + 2) * loss k ρ ^ 2 ≤ 4 * k.sqrt := by
  let u := ρ + 2
  let p := (span k.sqrt ρ).sqrt.sqrt.sqrt
  have hb : span k.sqrt ρ ≤ 3 * u * k.sqrt := Nat.mul_le_mul (by unfold u; omega)
    (Nat.sub_le _ _)
  have hl := Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hb))
  have hp : u * (60 * p) ^ 2 ≤ k.sqrt :=
    (Nat.mul_le_mul_left u (Nat.pow_le_pow_left (Nat.mul_le_mul_left 60 hl) 2)).trans
      (width (by omega) ht)
  have hf : u * (242 + 6 * ρ) ^ 2 ≤ k.sqrt := by
    rw [show 242 + 6 * ρ = 230 + 6 * u by unfold u; omega]
    exact fixed_cost (by omega) ht hr
  have hs : loss k ρ ^ 2 ≤ 2 * (60 * p) ^ 2 + 2 * (242 + 6 * ρ) ^ 2 := by
    change (60 * p + (242 + 6 * ρ)) ^ 2 ≤ _
    nlinarith only [sq_nonneg (60 * (p : ℤ) - (242 + 6 * (ρ : ℤ)))]
  change u * _ ≤ _
  nlinarith only [hp, hf, Nat.mul_le_mul_left u hs]

theorem room (ht : 65536 * (ρ + 2) ^ 2 ≤ k.sqrt) :
    65536 * (ρ + 1 + 1) ≤ k.sqrt := by
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (ρ + 2)
  omega

theorem step (ht : 65536 * (ρ + 2) ^ 2 ≤ k.sqrt)
    (hr : 49 * (ρ + 2) ^ 3 ≤ k.sqrt) :
    3 * finePrice k k.sqrt ρ + 48 + 10 * (ρ + 1) <
      23 * k.sqrt + (peakDemand k (ρ + 1) - 1).sqrt + 1 := by
  have hh := room ht
  have hl := combined ht hr
  have hd : (peakDemand k ρ).sqrt ^ 2 ≤ 91 * ((ρ + 2) * k.sqrt) := by
    rw [← mul_assoc]
    exact ((Nat.sqrt_le' _).trans (peakDemand_upper k ρ)).trans
      (Nat.mul_le_mul_right _ (by omega))
  have hs : loss k ρ * (peakDemand k ρ).sqrt < 20 * k.sqrt := by
    apply lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
    nlinarith only [Nat.mul_le_mul_left (loss k ρ ^ 2) hd, Nat.mul_le_mul_right k.sqrt hl,
      Nat.pow_le_pow_left (show 1 ≤ k.sqrt by omega) 2]
  apply step_test (by omega)
  nlinarith only [hs, hl, Nat.zero_le (ρ * loss k ρ ^ 2)]

end Symp.Checks.TripartiteLatin.FineWindow
