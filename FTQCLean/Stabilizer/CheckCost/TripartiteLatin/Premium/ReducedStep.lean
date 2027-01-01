/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.ReducedWindow

/-!
# Separating two successive caps after reducing the board

The difference of the two floor roots pays for the panel, the
remaining linear error and the one gate recovered by using a
shorter register. The test includes this last gate so it applies
to both total work and the premium.
-/

open StabCode.Work

namespace Symp.Checks.TripartiteLatin.ReducedWindow

/-- Sufficient separation in three times the price. -/
def stepCost (t ρ : ℕ) :=
  60 * (reducedSpan t ρ).sqrt.sqrt.sqrt + 255 + 173 * ρ / 100

variable {k ρ : ℕ}

theorem step_test (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt)
    (hs : (peakDemand k ρ).sqrt + stepCost k.sqrt ρ ≤ (peakDemand k (ρ + 1)).sqrt) :
    3 * (reducedPrice k ρ + 1) + 48 + 9 * (ρ + 1) + (ρ + 1) / 132 <
      23 * k.sqrt + (peakDemand k (ρ + 1)).sqrt := by
  have := Offset.price hρ hk
  have := Offset.small hk
  unfold stepCost at hs
  omega

/-- A test independent of the position between two squares. -/
theorem root_step (h : (224 + 42 * ρ) * stepCost k.sqrt ρ ^ 2 ≤ 441 * k.sqrt) :
    (peakDemand k ρ).sqrt + stepCost k.sqrt ρ ≤ (peakDemand k (ρ + 1)).sqrt := by
  let x := (peakDemand k ρ).sqrt
  let z := stepCost k.sqrt ρ
  have he : peakDemand k (ρ + 1) = peakDemand k ρ + 42 * k.sqrt := by
    unfold peakDemand
    ring
  have hl : z ^ 2 ≤ 42 * k.sqrt := by
    change (224 + 42 * ρ) * z ^ 2 ≤ _ at h
    nlinarith only [h, Nat.zero_le k.sqrt, Nat.zero_le (ρ * z ^ 2)]
  have hu : 4 * z ^ 2 * (peakDemand k ρ + 42 * k.sqrt) ≤ (42 * k.sqrt) ^ 2 := by
    rw [← he]
    change (224 + 42 * ρ) * z ^ 2 ≤ _ at h
    nlinarith only [Nat.mul_le_mul_right k.sqrt h,
      Nat.mul_le_mul_left (z ^ 2) (peakDemand_upper k (ρ + 1))]
  have hx : x ^ 2 ≤ peakDemand k ρ := Nat.sqrt_le' _
  have hh : 2 * z * x ≤ 42 * k.sqrt - z ^ 2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    have hd := Nat.sub_add_cancel hl
    nlinarith only [hu, Nat.mul_le_mul_left (z ^ 2) hx, congrArg (· ^ 2) hd,
      Nat.mul_le_mul_left (z ^ 2) hd.le, Nat.zero_le (z ^ 4)]
  rw [Nat.le_sqrt', he]
  change (x + z) ^ 2 ≤ _
  nlinarith only [hh, hx, Nat.sub_add_cancel hl]

/-- The reduced width is at most half the previous uniform
upper bound `3(ρ+6)t`. -/
theorem panel_bound {t : ℕ} (hρ : 1 ≤ ρ) (ht : 65536 + 5500 * ρ ≤ t) :
    2 * reducedSpan t ρ ≤ 3 * (ρ + 6) * t := by
  have h := Offset.choose hρ ht
  have ha := h.batches
  have hb := h.near
  have := Offset.small ht
  have hl : 2 * (1 + 3 * (ρ - 3 * offset t ρ)) ≤ 3 * (ρ + 6) := by omega
  simp only [reducedSpan, span, ← mul_assoc]
  exact Nat.mul_le_mul hl (by omega)

variable {t u : ℕ}

private theorem width (hp : 2 * reducedSpan t ρ ≤ 3 * u * t)
    (ht : 32768 ^ 3 * u ^ 5 ≤ t ^ 3) :
    u * (600 * (reducedSpan t ρ).sqrt.sqrt.sqrt) ^ 2 ≤ 169 * t := by
  let p := (reducedSpan t ρ).sqrt.sqrt.sqrt
  have he : p ^ 8 ≤ reducedSpan t ρ := by
    rw [show p ^ 8 = ((p ^ 2) ^ 2) ^ 2 by ring]
    exact (Nat.pow_le_pow_left ((Nat.pow_le_pow_left (Nat.sqrt_le' _) 2).trans
      (Nat.sqrt_le' _)) 2).trans (Nat.sqrt_le' _)
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (Nat.zero_le _)
  change (u * (600 * p) ^ 2) ^ 4 ≤ _
  have hs := (Nat.mul_le_mul_left 2 he).trans hp
  nlinarith only [Nat.mul_le_mul_left (u ^ 4) hs, Nat.mul_le_mul_right t ht, Nat.zero_le (t ^ 4)]

private theorem linear (hu : 7 ≤ u) (ht : 32768 ^ 3 * u ^ 5 ≤ t ^ 3) :
    100000 * u ≤ t := by
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Nat.zero_le _)
  nlinarith only [ht, Nat.mul_le_mul_left (u ^ 3) (Nat.pow_le_pow_left hu 2),
    Nat.zero_le (u ^ 3)]

private theorem fixed (hu : 7 ≤ u) (ht : 32768 ^ 3 * u ^ 5 ≤ t ^ 3) (hr : u ^ 3 ≤ t) :
    u * (24500 + 173 * u) ^ 2 ≤ 190 ^ 2 * t := by
  rcases le_total 1500 u with h | h
  · have hx : 24500 + 173 * u ≤ 190 * u := by omega
    nlinarith only [hr, Nat.mul_le_mul_left u (Nat.pow_le_pow_left hx 2)]
  rcases le_total u 150 with hl | hl
  · have hx : 24500 + 173 * u ≤ 60000 := by omega
    nlinarith only [linear hu ht, Nat.mul_le_mul_left u (Nat.pow_le_pow_left hx 2),
      Nat.zero_le t]
  have hs : 800000 * u ≤ t := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Nat.zero_le _)
    nlinarith only [ht, Nat.mul_le_mul_left (u ^ 3) (Nat.pow_le_pow_left hl 2),
      Nat.zero_le (u ^ 3)]
  have hc : 9 * u ^ 3 ≤ 5 * t := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Nat.zero_le _)
    nlinarith only [ht, Nat.mul_le_mul_left (u ^ 5) (Nat.pow_le_pow_left h 4),
      Nat.zero_le (u ^ 5)]
  have hh : 4 * (24500 + 173 * u) ^ 2 ≤ 5 * (173 * u) ^ 2 + 20 * 24500 ^ 2 := by
    nlinarith only [sq_nonneg (173 * (u : ℤ) - 4 * 24500)]
  nlinarith only [hs, hc, Nat.mul_le_mul_left u hh, Nat.zero_le t]

theorem step_room (hρ : 1 ≤ ρ) (ht : 32768 ^ 3 * (ρ + 6) ^ 5 ≤ t ^ 3) :
    65536 + 5500 * (ρ + 1) ≤ t := by
  have hl := linear (show 7 ≤ ρ + 6 by omega) ht
  linarith only [hl, hρ]

/-- A uniform sufficient condition. The two scales in `t`
are `(ρ+6)^(5/3)` for the panel and `(ρ+6)^3` for the
linear error. -/
theorem step (hρ : 1 ≤ ρ) (ht : 32768 ^ 3 * (ρ + 6) ^ 5 ≤ t ^ 3)
    (hr : (ρ + 6) ^ 3 ≤ t) :
    (224 + 42 * ρ) * stepCost t ρ ^ 2 ≤ 441 * t := by
  let u := ρ + 6
  let a := 600 * (reducedSpan t ρ).sqrt.sqrt.sqrt
  let b := 24500 + 173 * u
  have hk := step_room hρ ht
  have hp : u * a ^ 2 ≤ 169 * t := width (panel_bound hρ (by omega)) ht
  have hf : u * b ^ 2 ≤ 190 ^ 2 * t := fixed (by omega) ht hr
  have hs : 100 * stepCost t ρ ≤ 10 * a + b := by unfold stepCost a b u; omega
  have hh : 247 * (10 * a + b) ^ 2 ≤ 60800 * a ^ 2 + 416 * b ^ 2 := by
    nlinarith only [sq_nonneg (190 * (a : ℤ) - 13 * b)]
  have hx : 4 * (u * stepCost t ρ ^ 2) ≤ 41 * t := by
    nlinarith only [hp, hf, Nat.mul_le_mul_left u hh, Nat.mul_le_mul_left u
      (Nat.pow_le_pow_left hs 2), Nat.zero_le t]
  have hl : 224 + 42 * ρ ≤ 42 * u := by unfold u; omega
  nlinarith only [hx, Nat.mul_le_mul_right (stepCost t ρ ^ 2) hl, Nat.zero_le t]

end Symp.Checks.TripartiteLatin.ReducedWindow
