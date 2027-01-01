/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact integer areas with nearly minimal perimeter

A square of side `s` just above `√m` can be shortened by a
square gap `z²` by using dimensions `s-z` and `s+z`. Choose
the gap with the right parity. The new remainder fits into a
second rectangle of width two and height `O(m^{1/4})`.
-/

namespace Symp.Checks.PairedLatin.Rectangles

private theorem choose_gap (g : ℕ) : ∃ z : ℕ, g ≤ z ^ 2 ∧ z ^ 2 ≤ g + 4 * z ∧
    z ^ 2 % 2 = g % 2 ∧ z ≤ g.sqrt + 2 := by
  have hr := Nat.sqrt_le' g
  have hs := Nat.lt_succ_sqrt' g
  rw [Nat.succ_eq_add_one] at hs
  have parity (x : ℕ) : x ^ 2 % 2 = x % 2 := by
    rw [sq, Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h]
  by_cases he : (g.sqrt + 1) % 2 = g % 2
  · exact ⟨g.sqrt + 1, hs.le, by linarith, (parity _).trans he, by omega⟩
  refine ⟨g.sqrt + 2, by linarith, by linarith, ?_, le_rfl⟩
  rw [parity]
  omega

/-- Two rectangles of exact joint area `m`. Their combined
perimeter is at most `4√m + 4√(2√m+5) + 20`. -/
theorem pack {m : ℕ} (hm : 256 ≤ m) :
    ∃ x y t : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ t ∧ x * y + 2 * t = m ∧
      2 * (x + 2) + 2 * (y + t) ≤ 4 * m.sqrt + 4 * (2 * m.sqrt + 5).sqrt + 20 := by
  let s := m.sqrt + 1
  have hs : 17 ≤ s := Nat.succ_le_succ (Nat.le_sqrt.mpr hm)
  have hlo : m < s ^ 2 := Nat.lt_succ_sqrt' m
  have hhi : s ^ 2 + 4 ≤ m + (2 * m.sqrt + 5) := by
    unfold s
    linarith [Nat.sqrt_le' m]
  let g := s ^ 2 + 4 - m
  have he : g + m = s ^ 2 + 4 := Nat.sub_add_cancel (by omega)
  obtain ⟨z, hl, hu, hp, hz⟩ := choose_gap g
  have hz' := Nat.sqrt_le_sqrt (show g ≤ 2 * m.sqrt + 5 by omega)
  have hsmall : z + 2 ≤ s := by
    have ht : g.sqrt + 4 ≤ s := by
      by_contra! h
      have hr : s ≤ g.sqrt + 4 := by omega
      nlinarith only [hs, Nat.sqrt_le' g, show g ≤ 2 * s + 3 by omega,
        Nat.pow_le_pow_left hr 2, show g.sqrt + 4 ≥ 17 by omega]
    omega
  have ht : ∃ t, 2 ≤ t ∧ 2 * t + g = z ^ 2 + 4 := by
    refine ⟨(z ^ 2 + 4 - g) / 2, by omega, by omega⟩
  obtain ⟨t, ht, ht'⟩ := ht
  refine ⟨s - z, s + z, t, by omega, by omega, ht, ?_, by omega⟩
  have hx : (s - z) * (s + z) + z ^ 2 = s ^ 2 := by
    have : s - z + z = s := Nat.sub_add_cancel (by omega)
    linarith only [congrArg (fun v : ℕ => (s + z) * v) this]
  omega

theorem pack_short {m : ℕ} (hm : 256 ≤ m) :
    2 * (2 * m.sqrt + 5).sqrt + 3 ≤ m.sqrt := by
  have ha : 16 ≤ m.sqrt := Nat.le_sqrt.mpr hm
  by_contra! h
  have hl : m.sqrt ≤ 2 * (2 * m.sqrt + 5).sqrt + 2 := by omega
  nlinarith [Nat.pow_le_pow_left hl 2, Nat.sqrt_le' (2 * m.sqrt + 5)]

theorem pack_room {m : ℕ} (hm : 256 ≤ m) :
    4 * (4 * m.sqrt + 4 * (2 * m.sqrt + 5).sqrt + 20) + 4 ≤ 2 * m := by
  have ha : 16 ≤ m.sqrt := Nat.le_sqrt.mpr hm
  have := pack_short hm
  nlinarith [Nat.sqrt_le' m]

end Symp.Checks.PairedLatin.Rectangles
