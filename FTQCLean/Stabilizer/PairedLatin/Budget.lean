/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.PairedLatin.Packing
import FTQCLean.Stabilizer.PairedLatin.Rectangles
import FTQCLean.Stabilizer.TrimBudget

/-!
# Finite budgets for paired Latin codes

The bulk premium is `23u` for a payload near `9u²`. The correction
is the perimeter of the smaller rectangles minus three per extra
site. They can have any desired area above a fixed threshold.
-/

open Symp.Checks.PairedLatin.Rectangles

namespace StabCode.Work.Fits

variable {J : Type*} [Fintype J] {k R e u h m s : ℕ}

/-- A certificate from any list of half-dimensions. -/
theorem panels (a b : J → ℕ) (ha : ∀ j, 2 ≤ a j) (hb : ∀ j, 2 ≤ b j)
    (hu : 2 * ∑ j, a j * b j = u) (hh : 2 * (∑ j, a j) + 2 * ∑ j, b j = h)
    (hs : 4 * h + 4 ≤ u) (hk : k + 2 * u = 9 * u ^ 2 + Fintype.card J)
    (hr : 9 * u + 1 ≤ R) (he : 23 * u + h ≤ e + 3 * Fintype.card J) :
    Fits k R e := by
  have hw := work a b ha hb hu hh hs
  have := Nat.le_self_pow (by decide : 2 ≠ 0) u
  exact ⟨_, by omega, hw.mono (by omega) (by omega)⟩

/-- One extra panel suffices at square half-areas. -/
theorem paired_square (hs : 9 ≤ s) (hu : 2 * s ^ 2 = u)
    (hk : k + 2 * u = 9 * u ^ 2 + 1) (hr : 9 * u + 1 ≤ R) (he : 23 * u + 4 * s ≤ e + 3) :
    Fits k R e := by
  apply panels (u := u) (h := 4 * s) (fun _ : Unit => s) (fun _ => s)
    (fun _ => by omega) (fun _ => by omega)
  · simpa [sq] using hu
  · simp; omega
  · nlinarith
  · simpa using hk
  · exact hr
  simpa using he

/-- Two extra panels with prescribed sizes. -/
theorem paired_two {x y t : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (ht : 2 ≤ t)
    (hu : 2 * (x * y + 2 * t) = u) (hh : 2 * (x + 2) + 2 * (y + t) = h)
    (hs : 4 * h + 4 ≤ u) (hk : k + 2 * u = 9 * u ^ 2 + 2)
    (hr : 9 * u + 1 ≤ R) (he : 23 * u + h ≤ e + 6) :
    Fits k R e := by
  apply panels (u := u) (h := h) (fun j : Bool => if j then x else 2)
    (fun j => if j then y else t) (by simp [hx]) (by simp [hy, ht])
  · simpa [Fintype.sum_bool, add_comm] using hu
  · simpa [Fintype.sum_bool, add_comm] using hh
  · exact hs
  · simpa using hk
  · exact hr
  simpa using he

/-- Uniform guarantee for every sufficiently large even `u = 2m`.
The premium is `46m+4√m+O(m^{1/4})`. -/
theorem paired_area (hm : 256 ≤ m) (hk : k + 4 * m = (6 * m) ^ 2 + 2)
    (hr : 18 * m + 1 ≤ R)
    (he : 46 * m + 4 * m.sqrt + 4 * (2 * m.sqrt + 5).sqrt + 14 ≤ e) :
    Fits k R e := by
  obtain ⟨x, y, t, hx, hy, ht, ha, hp⟩ := pack hm
  exact paired_two hx hy ht (congrArg (2 * ·) ha) rfl
    (by have := pack_room hm; omega) (by linarith) (by omega) (by omega)

/-- At most `6√m+8` extra work suffices for the two integer
rectangles after crediting their contribution to the payload. -/
theorem paired_even (hm : 256 ≤ m) :
    Fits ((6 * m) ^ 2 + 2 - 4 * m) (18 * m + 1) (46 * m + 6 * m.sqrt + 8) := by
  have := pack_short hm
  apply paired_area hm _ le_rfl (by omega)
  exact Nat.sub_add_cancel (by nlinarith)

private theorem reduce (k : ℕ) (hm : 256 ≤ k.sqrt / 6) :
    ∃ l ≤ 13 * k.sqrt, l ≤ k ∧
      Fits (k - l) (3 * k.sqrt + 1) (23 * k.sqrt / 3 + (13 * k.sqrt).sqrt + 8) := by
  let m := k.sqrt / 6
  have hm' : 256 ≤ m := hm
  have hl : 6 * m ≤ k.sqrt := by unfold m; omega
  have hu : k.sqrt + 1 ≤ 6 * m + 6 := by unfold m; omega
  have ha := Nat.pow_le_pow_left hl 2
  have hb := Nat.pow_le_pow_left hu 2
  have h₀ := Nat.lt_succ_sqrt' k
  rw [Nat.succ_eq_add_one] at h₀
  let p := (6 * m) ^ 2 + 2 - 4 * m
  have hp : p + 4 * m = (6 * m) ^ 2 + 2 := Nat.sub_add_cancel (by nlinarith)
  have hp' : p ≤ k := by have := Nat.sqrt_le' k; omega
  have he : 6 * m.sqrt ≤ (13 * k.sqrt).sqrt := Nat.le_sqrt.mpr (by
    nlinarith [Nat.sqrt_le' m])
  refine ⟨k - p, Nat.sub_le_iff_le_add.mpr ?_, Nat.sub_le _ _, ?_⟩
  · linarith
  rw [Nat.sub_sub_self hp']
  exact (paired_even hm').mono (by omega) (by omega)

private theorem small (t : ℕ) (h : t < 1536) :
    t ≤ 12 * (13 * t).sqrt + 12 ∧ 12 * (2 * t).sqrt ≤ 5 * (13 * t).sqrt + 5 := by
  have hl := Nat.lt_succ_sqrt' (13 * t)
  rw [Nat.succ_eq_add_one] at hl
  constructor
  · by_contra! hh
    have ht : 12 * ((13 * t).sqrt + 1) ≤ t := by omega
    nlinarith [Nat.pow_le_pow_left ht 2]
  by_contra! hh
  have ht : 5 * ((13 * t).sqrt + 1) ≤ 12 * (2 * t).sqrt := by omega
  nlinarith [Nat.pow_le_pow_left ht 2, Nat.sqrt_le' (2 * t)]

/-- **A fourth-root correction for every payload.** The leading
space and excess work are `3√k` and `(23/3)√k` respectively. -/
theorem paired (k : ℕ) :
    Fits k (3 * k.sqrt + 3 * (13 * k.sqrt).sqrt + 5 * (2 * (13 * k.sqrt).sqrt).sqrt + 15)
      (23 * k.sqrt / 3 + 9 * (13 * k.sqrt).sqrt + 12 * (2 * (13 * k.sqrt).sqrt).sqrt + 39) := by
  by_cases hm : 256 ≤ k.sqrt / 6
  · obtain ⟨l, hl, h, hf⟩ := reduce k hm
    have hp := hf.add (trim_two l)
    rw [Nat.sub_add_cancel h] at hp
    have ha := Nat.sqrt_le_sqrt hl
    have hb := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 2 ha)
    exact hp.mono (by omega) (by omega)
  obtain ⟨h, hu⟩ := small k.sqrt (by omega)
  rcases Nat.eq_zero_or_pos k.sqrt with ht | ht
  · exact (trim_two k).mono (by simp [ht]) (by simp [ht])
  have ha : 3 ≤ (13 * k.sqrt).sqrt := Nat.le_sqrt.mpr (by omega)
  exact (trim_two k).mono (by omega) (by omega)

end StabCode.Work.Fits
