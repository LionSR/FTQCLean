/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Contour

/-!
# Fitting the internal triangles after rounding

Round the payload in groups of four. The parity of the
external length determines whether to use a six-cycle.
At most three squares of order two fix the remaining residue.
Both rectangles have enough room even at the transition
`quota k b = 6b`.
-/

namespace Symp.Checks.TripartiteLatin

/-- A panel with `4q` internal triangles, `d` remaining
positions per list, and `n` extra squares. -/
structure Fit (k b x l w a s q d n : ℕ) : Prop extends Contour k b x l w a s where
  capacity : q ≤ l * min l a
  count : x * (l + 2 * a + 1) - 6 * q + d = w
  payload : k + 2 * w = b ^ 2 + 4 * q + (3 + 3 * (d % 2) + 5 * n)
  reserve : 29 ≤ d
  remaining : d ≤ 98 + 2 * s
  squares : n ≤ 3

/-- The residue depends on the list length, independently of how
the outer vertices are distributed between the two classes. -/
theorem Range.residue {k b x w : ℕ} (h : Range k b) (hl : b + x = 3 * w) (hx : 100 ≤ x) :
    ∃ q n, k + 2 * w = b ^ 2 + 4 * q + (3 + 3 * (w % 2) + 5 * n) ∧ n ≤ 3 := by
  have := h.lower
  let r := k + 2 * w - b ^ 2 - (3 + 3 * (w % 2))
  refine ⟨(r - 5 * (r % 4)) / 4, r % 4, ?_, by omega⟩
  unfold r
  omega

namespace Contour

variable {k b x l w a s q g : ℕ} (h : Contour k b x l w a s)
include h

private theorem space (hp : k + 2 * w = b ^ 2 + 4 * q + g)
    (hg : 3 ≤ g) (hu : g ≤ 21) :
    ∃ d, x * (l + 2 * a + 1) + d = w + 6 * q ∧ 29 ≤ d ∧ d ≤ 98 + 2 * s ∧
      3 * x ^ 2 + 12 * x * a + 6 * d + 9 * g = area k b + 2 * x := by
  let z := x * (l + 2 * a + 1)
  have he : 6 * z = 3 * x ^ 2 + 12 * x * a + 6 * x := by
    unfold z
    nlinarith only [congrArg (x * ·) h.even]
  obtain ⟨ht, hf, _⟩ := h.eqns
  have := h.room
  have := h.close
  have := h.lists
  refine ⟨w + 6 * q - z, ?_⟩
  change z + _ = _ ∧ _
  omega

private theorem capacity (hp : k + 2 * w = b ^ 2 + 4 * q + g)
    (hc : 3 * x ^ 2 + 12 * x * a + 6 * (98 + 2 * s) + 9 * g ≥ area k b + 2 * x)
    (hu : g ≤ 21) : q ≤ l * min l a := by
  let R := (7 * area k b).sqrt
  have hn : 36 * q + 2 * b + 9 * g = area k b + 6 * x := by
    obtain ⟨ht, hf, _⟩ := h.eqns
    have := h.lists
    omega
  have hx := h.size
  have hi : area k b ≤ 14 * b := by have := h.balanced; have := h.eqns.2.1; omega
  have hl : 5 * (R + 1) ≤ 42 * x + 12 := h.low
  have ht : 7 * x + 45 ≤ R := h.high
  have h₁ : 4 * q ≤ x ^ 2 := by
    have hr : 7 * area k b < (R + 1) ^ 2 := Nat.lt_succ_sqrt' _
    nlinarith only [Nat.pow_le_pow_left hl 2, hr, hn, hi, hx, Nat.mul_le_mul_right x hx,
      Nat.zero_le g]
  have h₂ : 4 * q ≤ 2 * x * a := by
    have hr : R ^ 2 ≤ 7 * area k b := Nat.sqrt_le' _
    have hs : 8 * s ≤ R := h.small
    nlinarith only [Nat.pow_le_pow_left ht 2, hr, hn, hi, hl, hs, hc, hx, hu]
  rw [h.even] at h₁ h₂
  rcases min_choice l a with hh | hh <;> rw [hh] <;> nlinarith only [h₁, h₂]

theorem fit : ∃ q d n, Fit k b x l w a s q d n := by
  obtain ⟨q, n, hp, hn⟩ := h.toRange.residue h.lists h.size
  obtain ⟨d, he, hd, hs, hf⟩ := h.space hp (by omega) (by omega)
  have ht := h.capacity hp (by omega) (by omega)
  have hh : 6 * q ≤ x * (l + 2 * a + 1) := by
    have hl := ht.trans (Nat.mul_le_mul_left l (min_le_left _ _))
    have ha := ht.trans (Nat.mul_le_mul_left l (min_le_right _ _))
    rw [h.even]
    nlinarith only [hl, ha, Nat.zero_le l]
  have hu : d % 2 = w % 2 := by
    rw [h.even, mul_assoc] at he
    omega
  exact ⟨q, d, n, h, ht, by omega, by rwa [hu], hd, hs, hn⟩

end Contour

end Symp.Checks.TripartiteLatin
