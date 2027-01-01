/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.PanelPrice

/-!
# Separating successive deadlines with unequal panels

A unit of saving adds `42t` to the squared demand. If the
sixteenth root of the width and the linear error are small
enough, this pays for all the rounding, even allowing one
extra interaction at the shorter length.
-/

open StabCode.Work

namespace Symp.Checks.TripartiteLatin.PanelStep

/-- Combined loss in three times the price. -/
def loss (t ρ : ℕ) :=
  60 * (reducedSpan t ρ).sqrt.sqrt.sqrt.sqrt + 243 + 173 * ρ / 100

variable {k t ρ : ℕ}

theorem test (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt) (ht : 172000 ≤ k.sqrt)
    (hs : (peakDemand k ρ).sqrt + loss k.sqrt ρ ≤ (peakDemand k (ρ + 1)).sqrt) :
    3 * (panelPrice k ρ + 1) + 48 + 9 * (ρ + 1) + (ρ + 1) / 132 <
      23 * k.sqrt + (peakDemand k (ρ + 1)).sqrt := by
  have := panelPrice_bound hρ hk ht
  have := Offset.small hk
  unfold loss at hs
  omega

/-- Bound the cross term by completing a square with weight
`2ρ+9`. This works at every position between two squares. -/
theorem root_step (hl : 2 * (ρ + 5) * loss k.sqrt ρ ^ 2 ≤ 21 * k.sqrt) :
    (peakDemand k ρ).sqrt + loss k.sqrt ρ ≤ (peakDemand k (ρ + 1)).sqrt := by
  let x := (peakDemand k ρ).sqrt
  let z := loss k.sqrt ρ
  let u := 2 * ρ + 9
  have hx : x ^ 2 ≤ peakDemand k ρ := Nat.sqrt_le' _
  have hu : x ^ 2 ≤ 21 * u * k.sqrt :=
    (hx.trans (peakDemand_upper k ρ)).trans (Nat.mul_le_mul_right _ (by unfold u; omega))
  have hc : 2 * z * x ≤ u * z ^ 2 + 21 * k.sqrt := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < u by unfold u; omega)
    nlinarith only [hu, sq_nonneg ((u : ℤ) * z - x)]
  have he : peakDemand k (ρ + 1) = peakDemand k ρ + 42 * k.sqrt := by
    unfold peakDemand
    ring
  rw [Nat.le_sqrt', he]
  change (x + z) ^ 2 ≤ _
  change 2 * (ρ + 5) * z ^ 2 ≤ _ at hl
  unfold u at hc
  nlinarith only [hx, hc, hl]

private theorem width (hρ : 1 ≤ ρ) (ht : 65536 + 5500 * ρ ≤ t) :
    2 * (reducedSpan t ρ).sqrt.sqrt.sqrt.sqrt ^ 16 ≤ 3 * (ρ + 5) * t := by
  let B := reducedSpan t ρ
  have he := sixteenth_le B
  have h := Offset.choose hρ ht
  have ha := h.batches
  have hb := h.near
  have := Offset.small ht
  have hl : 2 * (1 + 3 * (ρ - 3 * offset t ρ)) ≤ 3 * (ρ + 5) := by
    by_cases hh : ρ ≤ 2 <;> omega
  apply (Nat.mul_le_mul_left 2 he).trans
  simp only [B, reducedSpan, span, ← mul_assoc]
  exact Nat.mul_le_mul hl (by omega)

variable {u p a b x y : ℕ}

private theorem power (hp : 2 * p ^ 16 ≤ 3 * u * t)
    (ht : 3 * 6000 ^ 16 * u ^ 9 ≤ 2 * a ^ 16 * t ^ 7) :
    u * (6000 * p) ^ 2 ≤ a ^ 2 * t := by
  apply le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (Nat.zero_le _)
  nlinarith only [Nat.mul_le_mul_left (6000 ^ 16 * u ^ 8) hp, Nat.mul_le_mul_right t ht]

private theorem combine (hx : u * x ^ 2 ≤ a ^ 2 * t) (hy : u * y ^ 2 ≤ b ^ 2 * t) :
    u * (x + y) ^ 2 ≤ (a + b) ^ 2 * t := by
  have hh : u * x * y ≤ a * b * t := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    nlinarith only [Nat.mul_le_mul hx hy]
  nlinarith only [hx, hy, hh]

/-- The constants `a,b` divide the available separation
between panel size and linear loss. -/
theorem split_bound (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ t) (hab : a + b ≤ 324)
    (ht : 3 * 6000 ^ 16 * (ρ + 5) ^ 9 ≤ 2 * a ^ 16 * t ^ 7)
    (hr : (ρ + 5) * (24300 + 173 * ρ) ^ 2 ≤ b ^ 2 * t) :
    2 * (ρ + 5) * loss t ρ ^ 2 ≤ 21 * t := by
  have hw := power (width hρ hk) ht
  have hh := (combine hw hr).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab 2))
  have hl : 100 * loss t ρ ≤
      6000 * (reducedSpan t ρ).sqrt.sqrt.sqrt.sqrt + (24300 + 173 * ρ) := by unfold loss; omega
  nlinarith only [hh, Nat.mul_le_mul_left (ρ + 5) (Nat.pow_le_pow_left hl 2), Nat.zero_le t]

theorem room (hρ : 1 ≤ ρ) (hr : (ρ + 5) * (24300 + 173 * ρ) ^ 2 ≤ 204 ^ 2 * t) :
    65536 + 5500 * (ρ + 1) ≤ t := by
  have hh := Nat.mul_le_mul_left (ρ + 5)
    (Nat.pow_le_pow_left (show 24300 ≤ 24300 + 173 * ρ by omega) 2)
  linarith only [hρ, hh.trans hr]

/-- A uniform sufficient condition. The power of `ρ+5` for
the panel is `9/7`, down from `5/3` at the previous rounding. -/
theorem uniform (hρ : 1 ≤ ρ) (ht : 8192 ^ 7 * (ρ + 5) ^ 9 ≤ t ^ 7)
    (hr : (ρ + 5) * (24300 + 173 * ρ) ^ 2 ≤ 204 ^ 2 * t) :
    2 * (ρ + 5) * loss t ρ ^ 2 ≤ 21 * t := by
  have hk := room hρ hr
  apply split_bound hρ (by omega) (a := 120) (by decide) _ hr
  nlinarith only [ht, Nat.zero_le ((ρ + 5) ^ 9)]

end Symp.Checks.TripartiteLatin.PanelStep
