/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Uniform
import FTQCLean.Stabilizer.CheckCost.PairedLatin.Budget

/-!
# Two simultaneous space and work budgets

With `t = ⌊√k⌋`, the square of width `t` serves the full interval
between squares on `3t + 1` checks. Rounding up the width only
in the last third gives a smaller worst-case price at the cost
of at most three extra checks.
-/

namespace Symp.Checks.TripartiteLatin

/-- Round up in the last third of the interval. -/
def width (k : ℕ) := if 3 * k ≤ 3 * k.sqrt ^ 2 + 4 * k.sqrt then k.sqrt else k.sqrt + 1

/-- Price at the tighter of the two space budgets. -/
def tight (k : ℕ) := price k k.sqrt

/-- Price allowing at most three additional checks. -/
def economy (k : ℕ) := price k (width k)

variable {k : ℕ}

theorem exact_range (hk : 65536 ≤ k.sqrt) : Range k k.sqrt := by
  have ht : k < (k.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' _
  exact ⟨hk, by have := Nat.sqrt_le' k; omega, by nlinarith only [ht]⟩

theorem width_bound (k : ℕ) : k.sqrt ≤ width k ∧ width k ≤ k.sqrt + 1 := by
  unfold width
  split <;> omega

theorem economy_range (hk : 65536 ≤ k.sqrt) :
    Range k (width k) ∧ quota k (width k) ≤ 8 * width k := by
  have h := exact_range hk
  unfold width
  split
  · exact ⟨h, by unfold quota; omega⟩
  rename_i hu
  have ht : k < (k.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' _
  refine ⟨⟨by omega, by nlinarith only [hu], by omega⟩, ?_⟩
  unfold quota
  omega

theorem Design.tight (hk : 65536 ≤ k.sqrt) : Design k k.sqrt (tight k) :=
  (exact_range hk).design

theorem Design.economy (hk : 65536 ≤ k.sqrt) : Design k (width k) (economy k) :=
  (economy_range hk).1.design

/-- Gates, including the explicit eighth-root remainder. -/
theorem tight_bound (hk : 65536 ≤ k.sqrt) :
    3 * tight k ≤ 23 * k.sqrt + 14 * k.sqrt.sqrt + 72 * k.sqrt.sqrt.sqrt + 387 := by
  have := (exact_range hk).tariff_bound
  unfold tight price
  omega

theorem economy_bound (hk : 65536 ≤ k.sqrt) :
    3 * economy k ≤ 23 * k.sqrt + 12 * k.sqrt.sqrt + 72 * k.sqrt.sqrt.sqrt + 494 := by
  obtain ⟨h, hh⟩ := economy_range hk
  have := h.near_tariff hh
  have step {a b : ℕ} (ha : a ≤ b + 1) : a.sqrt ≤ b.sqrt + 1 := by
    have hx := Nat.lt_succ_sqrt' b
    by_contra! hn
    have h₁ : b.sqrt + 2 ≤ a.sqrt := by omega
    nlinarith only [hx, ha, Nat.sqrt_le' a, Nat.pow_le_pow_left h₁ 2, Nat.zero_le b.sqrt]
  have hb := (width_bound k).2
  have hu := step hb
  have hp := step hu
  unfold economy price
  omega

/-- The tight design beats the earlier paired work bound
throughout the stated range, with a smaller physical register. -/
theorem improves (hk : 65536 ≤ k.sqrt) :
    tight k < PairedLatin.cost k ∧ economy k < PairedLatin.cost k ∧
      3 * k.sqrt + 4 < PairedLatin.room k := by
  obtain ⟨hu, _, hp, _⟩ := (exact_range hk).scale
  have hl : 3 * k.sqrt.sqrt ≤ (13 * k.sqrt).sqrt :=
    Nat.le_sqrt'.mpr (by nlinarith only [Nat.sqrt_le' k.sqrt, Nat.zero_le k.sqrt])
  have := tight_bound hk
  have := economy_bound hk
  unfold PairedLatin.cost PairedLatin.room
  omega

end Symp.Checks.TripartiteLatin

open Symp.Checks.TripartiteLatin

namespace StabCode.Work

variable {k : ℕ}

theorem Fits.tight (hk : 65536 ≤ k.sqrt) : Fits k (3 * k.sqrt + 1) (tight k) :=
  (Design.tight hk).fits

theorem Fits.economy (hk : 65536 ≤ k.sqrt) : Fits k (3 * k.sqrt + 4) (economy k) :=
  (Design.economy hk).fits.mono (by have := width_bound k; omega) le_rfl

theorem premium_shared (hk : 65536 ≤ k.sqrt) :
    3 * premium k ≤ 23 * k.sqrt + 12 * k.sqrt.sqrt + 72 * k.sqrt.sqrt.sqrt + 494 :=
  (Nat.mul_le_mul_left 3 (Fits.economy hk).premium_le).trans (economy_bound hk)

end StabCode.Work
