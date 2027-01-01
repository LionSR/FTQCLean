/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.Tiling

/-!
# Alternating square rings

The depth counts lattice steps to the outside of a square, with zero outside.
Rings of a fixed parity are separated by one full ring width. Every odd ring is
also separated from the outside. These facts hold for the final central ring,
including squares whose side is not a multiple of the width.
-/

open Finset

namespace AtomArray.Transport

variable {L w j d : ℕ} {z x y : Point}

/-- Distance to the complement in the maximum-coordinate metric. -/
def inward (z : Point) (L : ℕ) (x : Point) : ℕ :=
  (min (min (x.1 - z.1 + 1) (z.1 + L - x.1))
    (min (x.2 - z.2 + 1) (z.2 + L - x.2))).toNat

/-- Shrink a square by `a` lattice spacings along each side. -/
def inset (z : Point) (L a : ℕ) : Finset Point :=
  square (z.1 + a, z.2 + a) (L - 2 * a)

theorem mem_inset {a : ℕ} : x ∈ inset z L a ↔ a < inward z L x := by
  simp only [inset, square, mem_product, mem_Ico, inward]
  omega

theorem inward_le (z : Point) (L : ℕ) (x y : Point) :
    inward z L x ≤ inward z L y + span (x, y) := by
  by_contra! h
  have hx := mem_inset.mpr h
  have hy : y ∈ inset z L (inward z L y) := by
    simp only [inset, square, mem_product, mem_Ico, span] at hx ⊢
    omega
  exact (lt_irrefl _ (mem_inset.mp hy))

theorem inward_pos : 0 < inward z L x ↔ x ∈ square z L := by
  rw [← mem_inset]
  simp [inset]

/-- Number the rings starting at the outside. -/
def ringIndex (z : Point) (L w : ℕ) (x : Point) : ℕ := (inward z L x - 1) / w

theorem ring_bounds (hw : 0 < w) (hx : x ∈ square z L) :
    ringIndex z L w x * w < inward z L x ∧
      inward z L x ≤ (ringIndex z L w x + 1) * w := by
  unfold ringIndex
  have h := inward_pos.mpr hx
  rw [mul_comm _ w, mul_comm _ w]
  have h₁ := Nat.mul_div_le (inward z L x - 1) w
  have h₂ := Nat.lt_mul_div_succ (inward z L x - 1) hw
  omega

/-- All lattice sites of one ring. -/
def shell (z : Point) (L w j : ℕ) : Finset Point :=
  inset z L (j * w) \ inset z L ((j + 1) * w)

theorem mem_shell (hw : 0 < w) (hx : x ∈ square z L) :
    x ∈ shell z L w (ringIndex z L w x) := by
  rw [shell, mem_sdiff, mem_inset, mem_inset, not_lt]
  exact ring_bounds hw hx

theorem card_shell (hdw : 4 * w ^ 2 < d) (hL : 4 * w * (L - w) < d)
    (z : Point) (j : ℕ) : (shell z L w j).card < d := by
  have hs : inset z L ((j + 1) * w) ⊆ inset z L (j * w) := by
    intro x hx
    rw [mem_inset] at hx ⊢
    exact (Nat.mul_le_mul_right w (Nat.le_succ j)).trans_lt hx
  rw [shell, card_sdiff_of_subset hs, inset, inset, card_square, card_square]
  have he : L - 2 * ((j + 1) * w) = L - 2 * (j * w) - 2 * w := by
    rw [Nat.add_mul, one_mul, mul_add, Nat.sub_sub]
  rw [he]
  exact shell_small hdw ((Nat.mul_le_mul_left _ (by omega :
    L - 2 * (j * w) - w ≤ L - w)).trans_lt hL)

/-- Ring separation in either direction. -/
theorem ring_separated (hw : 0 < w) (hx : x ∈ square z L) (hy : y ∈ square z L)
    (he : ringIndex z L w x % 2 = ringIndex z L w y % 2)
    (hn : ringIndex z L w x ≠ ringIndex z L w y) : w + 1 ≤ span (x, y) := by
  obtain ⟨hx₁, hx₂⟩ := ring_bounds hw hx
  obtain ⟨hy₁, hy₂⟩ := ring_bounds hw hy
  rcases (show ringIndex z L w x + 2 ≤ ringIndex z L w y ∨
      ringIndex z L w y + 2 ≤ ringIndex z L w x by omega) with h | h
  · have := Nat.mul_le_mul_right w h
    rw [Nat.add_mul] at this hx₂
    have hl := inward_le z L y x
    simp only [span] at hl ⊢
    omega
  · have := Nat.mul_le_mul_right w h
    rw [Nat.add_mul] at this hy₂
    have hl := inward_le z L x y
    omega

theorem odd_separated (hw : 0 < w) (hx : x ∈ square z L) (hy : y ∉ square z L)
    (ho : ringIndex z L w x % 2 = 1) : w + 1 ≤ span (x, y) := by
  have h := (ring_bounds hw hx).1
  have hl := inward_le z L x y
  have hi : 1 ≤ ringIndex z L w x := by omega
  have hm := Nat.mul_le_mul_right w hi
  rw [← inward_pos] at hy
  omega

end AtomArray.Transport
