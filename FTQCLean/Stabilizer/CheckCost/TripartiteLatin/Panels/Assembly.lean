/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Fit
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Flexible
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Trim

/-!
# A panel with a correction of order `b^(1/8)`

The cost of the main panel is within a constant of the square
root prediction. Only `O(b^(1/4))` external positions remain,
so the two rectangles add `O(b^(1/8))` vertices. This is a
sixteenth-root error in the payload at a fixed saving.
-/

namespace Symp.Checks.TripartiteLatin

variable {k b x l w a s q d n : ℕ}

namespace Fit

variable (h : Fit k b x l w a s q d n)
include h

private theorem correction :
    3 * (d / 2).sqrt ≤ 10 * b.sqrt.sqrt.sqrt + 19 := by
  have hp : 4 ≤ b.sqrt.sqrt.sqrt := Nat.le_sqrt.mpr h.scale.2.1
  have ht : b.sqrt.sqrt < (b.sqrt.sqrt.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hd : d / 2 ≤ 11 * b.sqrt.sqrt + 101 := by have := h.root; have := h.remaining; omega
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
  nlinarith only [hp, ht, hd, Nat.sqrt_le' (d / 2), Nat.zero_le (b.sqrt.sqrt.sqrt ^ 2)]

private theorem main :
    Component (2 * a + 1) x (x * (l + 2 * a + 1) - 6 * q) 1 (4 * q)
      (2 * x + 2 * a + 1) := by
  have hx := h.size
  have he := h.even
  rw [he, show 2 * (2 * l) = 4 * l by omega]
  exact Component.flexible (by omega) h.capacity

private theorem symbols {u : ℕ} (hu : u ≤ 6 * (d / 2).sqrt + 17 + 6 * (d % 2) + 6 * n) :
    2 * a + 1 + u + 2 * x ≤ 6 * b.sqrt := by
  have ht : (7 * area k b).sqrt ≤ 14 * b.sqrt := by
    have hh := h.toRange.tariff_bound
    rwa [tariff, ite_eq_left h.balanced] at hh
  obtain ⟨hb, hs, hp, _⟩ := h.scale
  have hr : 4 ≤ b.sqrt.sqrt.sqrt := Nat.le_sqrt.mpr hs
  have hl := (Nat.mul_le_mul_right _ hr).trans (Nat.sqrt_le _)
  have := h.correction
  have := h.squares
  have := h.price
  have := h.high
  omega

/-- Keep the payload equation and space budget separate from
the price inequality for reuse on a smaller board. -/
theorem assemble :
    ∃ H J U P, Component H x w J U P ∧ k + 2 * w = b ^ 2 + J + U ∧
      H + 2 * x ≤ 6 * b.sqrt ∧ J ≤ 7 ∧
      3 * P ≤ x + 9 * J + (7 * area k b).sqrt + 60 * b.sqrt.sqrt.sqrt + 184 := by
  obtain ⟨u, c, hu⟩ := Component.trim h.reserve n
  have a := h.main.add c
  rw [h.count, add_zero] at a
  have := h.payload
  have := h.price
  have := h.correction
  have := h.squares
  exact ⟨_, _, _, _, a, by omega, h.symbols hu, by omega, by omega⟩

end Fit

/-- The width and panel cost on a balanced board. -/
theorem Range.assemble (h : Range k b) (hq : quota k b ≤ 6 * b) :
    ∃ x w H J U P, Component H x w J U P ∧ b + x = 3 * w ∧ k + 2 * w = b ^ 2 + J + U ∧
      H + 2 * x ≤ 6 * b.sqrt ∧ J ≤ 7 ∧
      3 * P ≤ x + 9 * J + (7 * area k b).sqrt + 60 * b.sqrt.sqrt.sqrt + 184 := by
  obtain ⟨_, _, _, _, _, f⟩ := h.contour hq
  obtain ⟨_, _, _, c⟩ := f.fit
  obtain ⟨_, _, _, _, p, hp⟩ := c.assemble
  exact ⟨_, _, _, _, _, _, p, f.lists, hp⟩

end Symp.Checks.TripartiteLatin
