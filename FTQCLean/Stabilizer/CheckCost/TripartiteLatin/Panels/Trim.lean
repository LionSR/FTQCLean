/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Parity
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Square

/-!
# A small correction with a prescribed panel count

We can reserve only 29 external positions per list. Two
rectangles handle the even part. A six-cycle handles odd
parity. Each extra square of order two adjusts the payload
by five without using any more positions.
-/

namespace Symp.Checks.TripartiteLatin.Component

/-- Pick the largest odd width below `√(m-4)`. Adjust the
other dimension by at most one for parity. -/
private theorem pair_of_rectangles {m : ℕ} (hm : 13 ≤ m) :
    ∃ h ≤ 6 * m.sqrt + 17, Component h 0 (2 * m) 2 0 h := by
  let s := (m - 4).sqrt
  let x := s - (s + 1) % 2
  have hs : 3 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hx : 3 ≤ x ∧ x ≤ s ∧ s ≤ x + 1 ∧ x % 2 = 1 := by unfold x; omega
  let y := (m - 4) / x
  let r := (m - 4) % x
  have he : x * y + r + 4 = m := by
    have : x * y + r = m - 4 := Nat.div_add_mod _ _
    omega
  have hr : r < x := Nat.mod_lt _ (by omega)
  have hl : x ≤ y := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < x)).mpr
    rw [← sq]
    exact (Nat.pow_le_pow_left hx.2.1 2).trans (Nat.sqrt_le' _)
  have hu : y ≤ x + 5 := by
    by_contra! hn
    have ht : m - 4 < (x + 2) ^ 2 :=
      (Nat.lt_succ_sqrt' _).trans_le (Nat.pow_le_pow_left (by omega) _)
    nlinarith only [he, ht, Nat.mul_le_mul_left x hn, Nat.zero_le r,
      Nat.sub_add_cancel (show 4 ≤ m by omega), hx.1]
  have ht : x ≤ m.sqrt := hx.2.1.trans (Nat.sqrt_le_sqrt (Nat.sub_le _ _))
  rcases Nat.mod_two_eq_zero_or_one r with h | h
  · have hw := two (x := x) (y := y) (t := (r + 4) / 2) (by omega) (by omega) (by omega)
    rw [show x * y + 2 * ((r + 4) / 2) = m by omega] at hw
    exact ⟨_, by omega, hw⟩
  have hw := two (x := x) (y := y - 1) (t := (r + x + 4) / 2) (by omega)
    (by omega) (by omega)
  have hd : x * (y - 1) + x = x * y := by
    rw [← Nat.mul_succ, show (y - 1).succ = y by omega]
  rw [show x * (y - 1) + 2 * ((r + x + 4) / 2) = m by omega] at hw
  exact ⟨_, by omega, hw⟩

private theorem small_squares (n : ℕ) : Component (6 * n) 0 0 n (4 * n) (6 * n) := by
  induction n with
  | zero => exact empty
  | succ n ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact ih.add (square (q := 2) (by decide))

/-- The correction consumes `3 + 3*(w%2) + 5*n` payload
units, including the main panel. -/
theorem trim {w : ℕ} (hw : 29 ≤ w) (n : ℕ) :
    ∃ h, Component h 0 w (2 + w % 2 + n) (2 * (w % 2) + 4 * n) h ∧
      h ≤ 6 * (w / 2).sqrt + 17 + 6 * (w % 2) + 6 * n := by
  rcases Nat.mod_two_eq_zero_or_one w with e | e
  · obtain ⟨h, hh, a⟩ := pair_of_rectangles (m := w / 2) (by omega)
    rw [show 2 * (w / 2) = w by omega] at a
    rw [e]
    exact ⟨_, a.add (small_squares n), by omega⟩
  obtain ⟨h, hh, a⟩ := pair_of_rectangles (m := w / 2 - 1) (by omega)
  have b := a.add odd
  rw [show 2 * (w / 2 - 1) + 3 = w by omega] at b
  have := Nat.sqrt_le_sqrt (Nat.sub_le (w / 2) 1)
  rw [e]
  exact ⟨_, b.add (small_squares n), by omega⟩

end Symp.Checks.TripartiteLatin.Component
