/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.UnequalPrice
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.ReducedWindow

/-!
# Unequal panels on the reduced board

The change of shape saves `20(p-⌊√p⌋)+4` gates in the
sufficient premium, where `p` is the eighth root of the
effective width, rounded down. No time or hardware is added.
-/

open StabCode.Work

namespace Symp.Checks.TripartiteLatin

/-- Both reductions at the deadline `3⌊√k⌋+1-ρ`. -/
def panelPrice (k ρ : ℕ) :=
  let j := offset k.sqrt ρ
  unequalPrice k (k.sqrt - j) (ρ - 3 * j)

theorem sixteenth_le (B : ℕ) : B.sqrt.sqrt.sqrt.sqrt ^ 16 ≤ B := by
  rw [show B.sqrt.sqrt.sqrt.sqrt ^ 16 = (((B.sqrt.sqrt.sqrt.sqrt ^ 2) ^ 2) ^ 2) ^ 2 by ring]
  apply le_trans _ (Nat.sqrt_le' B)
  apply Nat.pow_le_pow_left
  apply le_trans _ (Nat.sqrt_le' _)
  apply Nat.pow_le_pow_left
  exact (Nat.pow_le_pow_left (Nat.sqrt_le' _) 2).trans (Nat.sqrt_le' _)

variable {k ρ j r b e : ℕ}

namespace Offset

theorem unequal (h : Offset k.sqrt ρ j r b) :
    BatchDesign k b r (unequalPrice k (k.sqrt - j) r) := by
  obtain ⟨_, f, he, hq, ha⟩ :=
    h.translate (Nat.sqrt_le' _) (by nlinarith only [Nat.lt_succ_sqrt' k])
  obtain ⟨hb, hv⟩ := h.dimensions
  have := h.board
  have := h.batches
  have := h.room_left
  exact Balanced.unequal_of_translation f he hq ha (by omega) hb hv (by omega)

theorem enough (h : Offset k.sqrt ρ j r b) (ht : 172000 ≤ k.sqrt) :
    4096 ≤ (batchArea k (k.sqrt - j) r).sqrt := by
  have hw := h.room
  have hm := (Nat.le_add_right _ _).trans h.margin
  have hb := h.batches
  have hl : 98 * (k.sqrt - j) ≤ (56 + 42 * r) * (k.sqrt - j) :=
    Nat.mul_le_mul_right _ (by omega)
  have := (Nat.pow_le_pow_left (Nat.sub_le k.sqrt j) 2).trans (Nat.sqrt_le' k)
  apply Nat.le_sqrt'.mpr
  unfold batchArea
  omega

end Offset

theorem panelPrice_le (k ρ : ℕ) : panelPrice k ρ ≤ reducedPrice k ρ :=
  unequalPrice_le _ _ _

theorem panelPrice_saving (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt)
    (ht : 172000 ≤ k.sqrt) :
    let p := (reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt
    panelPrice k ρ + 20 * (p - p.sqrt) + 4 = reducedPrice k ρ := by
  have h := Offset.choose hρ hk
  have := h.board
  exact unequalPrice_saving (by omega) (h.enough ht)

/-- The corrected cost including the linear credit for the
reduced batch count. -/
theorem panelPrice_bound (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt)
    (ht : 172000 ≤ k.sqrt) :
    21 * panelPrice k ρ + 51 * ρ ≤ 161 * k.sqrt + 7 * (peakDemand k ρ).sqrt +
      420 * (reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt.sqrt + 1267 + 8 * (2 * ρ ^ 2 / k.sqrt) := by
  have := Offset.price hρ hk
  have := panelPrice_saving hρ hk ht
  omega

/-- In particular every fixed positive saving has a rounding
gap of order at most `k^(1/32)`. -/
theorem ReducedWindow.panel_gap (p : ReducedWindow k ρ e) (ht : 172000 ≤ k.sqrt) :
    panelPrice k ρ ≤ e +
      20 * (reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt.sqrt + 77 + 23 * ρ / 40 := by
  have := panelPrice_saving p.saving p.room ht
  have := p.gap
  omega

end Symp.Checks.TripartiteLatin
