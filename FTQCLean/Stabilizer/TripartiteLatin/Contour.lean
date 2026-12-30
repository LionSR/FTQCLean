/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TripartiteLatin.Tariff

/-!
# Rounding on a line of constant panel cost

Let `Y = 5x + 6a - 1`. The exact identity
`7(3x² + 12xa - 2x) = Y² - (Y - 7x)²` lets us vary both
dimensions at the same price. Choose `Y` just above `√(7F)`,
then round `Y - 7x` just above a second square root. The
remaining area is only of order `b^(1/4)` instead of `√b`.
-/

namespace Symp.Checks.TripartiteLatin

/-- The shorter side of a panel with even outer parts of size
`x = 2l` and third part of size `2a+1`. The offsets in `low`
and `high` provide the capacity for internal triangles. -/
structure Contour (k b x l w a s : ℕ) : Prop extends Range k b where
  balanced : quota k b ≤ 6 * b
  size : 100 ≤ x
  even : x = 2 * l
  lists : b + x = 3 * w
  price : 5 * x + 6 * a ≤ (7 * area k b).sqrt + 7
  low : 5 * ((7 * area k b).sqrt + 1) ≤ 42 * x + 12
  high : 7 * x + 45 ≤ (7 * area k b).sqrt
  small : 8 * s ≤ (7 * area k b).sqrt
  root : s ≤ 11 * b.sqrt.sqrt + 52
  room : 3 * x ^ 2 + 12 * x * a + 363 ≤ area k b + 2 * x
  close : area k b + 2 * x ≤ 3 * x ^ 2 + 12 * x * a + 615 + 12 * s

variable {k b x l w a s : ℕ}

private theorem gap_root {f R Y : ℕ} (hr : R = (7 * f).sqrt) (ht : 957 ≤ R)
    (hy : R < Y) (hu : Y ≤ R + 6) :
    ∃ s, 50 ≤ s ∧ 8 * s ≤ R ∧ s ^ 2 ≤ 12 * R + 2577 ∧
      Y ^ 2 + 2541 < 7 * f + (s + 1) ^ 2 ∧ 7 * f + s ^ 2 ≤ Y ^ 2 + 2541 := by
  have hh : 7 * f < Y ^ 2 := Nat.sqrt_lt'.mp (hr ▸ hy)
  let g := Y ^ 2 + 2541 - 7 * f
  have he : g + 7 * f = Y ^ 2 + 2541 := by unfold g; omega
  have hs : 50 ≤ g.sqrt := Nat.le_sqrt.mpr (by omega)
  have hl : R ^ 2 ≤ 7 * f := hr.symm ▸ Nat.sqrt_le' _
  have hx : g.sqrt ^ 2 ≤ 12 * R + 2577 := by
    nlinarith only [he, hl, Nat.pow_le_pow_left hu 2, Nat.sqrt_le' g]
  have hw : 8 * g.sqrt ≤ R := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    nlinarith only [hx, ht, Nat.mul_le_mul_right R ht]
  have := Nat.sqrt_le' g
  have : g < (g.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' g
  exact ⟨_, hs, hw, hx, by omega, by omega⟩

private theorem round_width {R Y : ℕ} (ht : 957 ≤ R) (hy : R < Y)
    (hu : Y ≤ R + 6) (hm : (Y + 1) % 6 = (4 * b) % 6)
    (hs : 50 ≤ s) (hw : 8 * s ≤ R) :
    ∃ x l w a, 100 ≤ x ∧ x = 2 * l ∧ b + x = 3 * w ∧ 5 * x + 6 * a = Y + 1 ∧
      5 * (R + 1) ≤ 42 * x + 12 ∧ 7 * x + 45 ≤ R ∧
      7 * x + (s + 1) ≤ Y ∧ Y ≤ 7 * x + (s + 42) := by
  let u := (Y - s - 1) / 14
  let l := u - (u + 2 * b) % 3
  let x := 2 * l
  have hx : 7 * x + (s + 1) ≤ Y ∧ Y ≤ 7 * x + (s + 42) := by unfold x l u; omega
  have he : b + x = 3 * ((b + x) / 3) := by unfold x l; omega
  have hl : x = 2 * l := rfl
  refine ⟨x, l, _, (Y + 1 - 5 * x) / 6, by omega, hl, he, by omega, by omega, by omega, hx⟩

private theorem remaining_area {Y f : ℕ} (ha : 5 * x + 6 * a = Y + 1)
    (hl : 7 * x + (s + 1) ≤ Y) (hu : Y ≤ 7 * x + (s + 42))
    (h₁ : Y ^ 2 + 2541 < 7 * f + (s + 1) ^ 2) (h₂ : 7 * f + s ^ 2 ≤ Y ^ 2 + 2541) :
    3 * x ^ 2 + 12 * x * a + 363 ≤ f + 2 * x ∧
    f + 2 * x ≤ 3 * x ^ 2 + 12 * x * a + 615 + 12 * s := by
  have h₃ := Nat.sub_add_cancel (show 7 * x ≤ Y by omega)
  have h₄ : (s + 1) ^ 2 ≤ (Y - 7 * x) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h₅ : (Y - 7 * x) ^ 2 ≤ (s + 42) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have he : Y ^ 2 + 14 * x = (Y - 7 * x) ^ 2 + 7 * (3 * x ^ 2 + 12 * x * a) := by
    nlinarith only [congrArg (· ^ 2) h₃, congrArg (x * ·) h₃, congrArg (x * ·) ha]
  constructor <;> nlinarith only [he, h₁, h₂, h₄, h₅]

theorem Range.contour (h : Range k b) (hq : quota k b ≤ 6 * b) :
    ∃ x l w a s, Contour k b x l w a s := by
  let R := (7 * area k b).sqrt
  obtain ⟨hf, he, _⟩ := h.eqns
  have ht : 957 ≤ R := Nat.le_sqrt.mpr (by have := h.lower; have := h.large; omega)
  have hr : R ≤ 10 * b.sqrt := by
    have := h.scale.1
    by_contra! hn
    have hl : R ^ 2 ≤ 7 * area k b := Nat.sqrt_le' _
    nlinarith only [hl, he, hq, this, Nat.mul_le_mul_right b.sqrt this, Nat.lt_succ_sqrt' b,
      Nat.pow_le_pow_left hn.le 2]
  let j := (R + 3) / 2
  let Y := 2 * (j + (2 * b + 2 * j) % 3) - 1
  have hy : R < Y ∧ Y ≤ R + 6 ∧ (Y + 1) % 6 = (4 * b) % 6 := by unfold Y j; omega
  obtain ⟨s, hs, hw, hg, h₁, h₂⟩ := gap_root (f := area k b) rfl ht hy.1 hy.2.1
  obtain ⟨x, l, w, a, hx, hl, hv, ha, hu, hd, h₃, h₄⟩ :=
    round_width ht hy.1 hy.2.1 hy.2.2 hs hw
  obtain ⟨hm, hn⟩ := remaining_area ha h₃ h₄ h₁ h₂
  refine ⟨x, l, w, a, s, h, hq, hx, hl, hv, ?_, hu, hd, hw, ?_, hm, hn⟩
  · change _ ≤ R + 7
    omega
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
  nlinarith only [hr, hg, Nat.lt_succ_sqrt' b.sqrt, Nat.zero_le b.sqrt.sqrt,
    Nat.zero_le (b.sqrt.sqrt ^ 2)]

end Symp.Checks.TripartiteLatin
