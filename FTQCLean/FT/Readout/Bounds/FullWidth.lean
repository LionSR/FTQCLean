/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.DepthOptimum

/-!
# A sharp square-root saving at one control per data site

The leading coefficient of minimum depth is seven quarters of the
base-two log length. The saving below this benchmark has exactly
square-root order. It is still necessary to pay the leading term
even with arbitrarily many more controls.
-/

namespace PauliReadout.Scale

variable {n s A : ℕ}

theorem bits (hs : Scale n s) :
    Nat.clog 2 n ≤ 2 * s ∧ 2 * s ≤ Nat.clog 2 n + 4 := by
  constructor
  · apply Nat.clog_le_of_le_pow
    rw [pow_mul]
    exact le_trans (by omega) hs.lo
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul, pow_add]
  have h := Nat.le_pow_clog (by decide : 1 < 2) n
  have := hs.hi
  norm_num
  omega

private theorem rows_small (hs : 16 ≤ s) : 2 * s + 6 ≤ 2 ^ (s.sqrt + 2) := by
  have h (u : ℕ) (hu : 4 ≤ u) :
      2 * (u ^ 2 + 2 * u) + 6 ≤ 2 ^ (u + 2) := by
    induction u, hu using Nat.le_induction with
    | base => decide
    | succ u hu ih =>
      rw [show u + 1 + 2 = u + 2 + 1 by omega, pow_succ 2 (u + 2)]
      nlinarith
  have ht := h s.sqrt (Nat.le_sqrt'.mpr hs)
  nlinarith [Nat.sqrt_le_add s]

/-- Width contributes a lower-order correction to the log height. -/
theorem height_band (hs : Scale n s) :
    height n s ≤ 2 * s ∧ 2 * s ≤ height n s + s.sqrt + 7 := by
  refine ⟨(Nat.clog_mono_right _ (Nat.div_le_self _ _)).trans hs.bits.1, ?_⟩
  let c := n / (2 * s + 6)
  have hc : 0 < c := Nat.div_pos hs.rows_le (by omega)
  have h₁ : n ≤ (2 * s + 6) * (2 * 2 ^ height n s) := by
    have ht : c ≤ 2 ^ height n s := Nat.le_pow_clog (by decide) _
    exact (Nat.lt_mul_div_succ n (by omega : 0 < 2 * s + 6)).le.trans
      (Nat.mul_le_mul_left _ (show c + 1 ≤ _ by omega))
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = 4 ^ s := pow_mul 2 2 s
    _ ≤ 16 * n := hs.hi
    _ ≤ 16 * (2 ^ (s.sqrt + 2) * (2 * 2 ^ height n s)) :=
      Nat.mul_le_mul_left _ (h₁.trans (Nat.mul_le_mul_right _ (rows_small hs.large)))
    _ = _ := by rw [pow_add, pow_add, pow_add]; ring

theorem full_width (hs : Scale n s) (ha : n ≤ A) :
    16 * (s.sqrt + 1) ≤ width n s A := by
  rw [width, min_eq_right ha, Nat.le_div_iff_mul_le (by omega : 0 < 2 * s + 6)]
  have hu : 4 ≤ s.sqrt := Nat.le_sqrt'.mpr hs.large
  have hv : 3 * (s.sqrt + 1) ≤ s := by nlinarith [Nat.sqrt_le' s]
  nlinarith [hs.room, Nat.mul_le_mul_right s hv]

/-- **Minimum depth including fanout and signs.** This finite
second-order sandwich is uniform over all `A ≥ n`. -/
theorem full_depth (hs : Scale n s) (ha : n ≤ A) :
    let t := leastDepth n (n - (2 * s + 6)) A
    7 * s ≤ 2 * t + 11 * s.sqrt + 26 ∧ 8 * t + s.sqrt ≤ 28 * s + 72 := by
  have hn : 0 < n := by have := hs.rows_le; omega
  obtain ⟨hl, hu⟩ := hs.wide_interval (hs.full_width ha)
  rw [min_eq_right ha] at hl hu
  have h₁ := Nat.mul_le_mul_right n hs.height_band.1
  have h₂ := Nat.mul_le_mul_right n hs.height_band.2
  constructor <;> apply Nat.le_of_mul_le_mul_right _ hn <;> linarith

/-- **Saving below seven quarters of the log length.** Written
with integer coefficients so the estimate also bounds the step
function of optimal circuit depths, without hidden rounding. -/
theorem full_bits (hs : Scale n s) (ha : n ≤ A) :
    let L := Nat.clog 2 n
    let t := leastDepth n (n - (2 * s + 6)) A
    14 * L ≤ 8 * t + 44 * L.sqrt + 104 ∧
      16 * t + L.sqrt ≤ 28 * L + 257 := by
  obtain ⟨h₁, h₂⟩ := hs.full_depth ha
  obtain ⟨h₃, h₄⟩ := hs.bits
  have h₅ := hs.large
  have h₆ := Nat.sqrt_le_sqrt (show s ≤ Nat.clog 2 n by omega)
  have h₇ : (Nat.clog 2 n).sqrt < 2 * (s.sqrt + 1) :=
    Nat.sqrt_lt'.mpr (by nlinarith [Nat.lt_succ_sqrt' s])
  dsimp only
  omega

end PauliReadout.Scale
