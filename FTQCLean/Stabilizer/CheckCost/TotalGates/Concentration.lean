/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.CornerParity.Pairs
import FTQCLean.Stabilizer.CheckCost.TotalGates.Dispersion

/-!
# The distribution of work at a small total gate count

Suppose the number of gates is at most `3k+d`, with
`3d ≤ 32t+D` for `t = ⌊√k⌋`. Charging one unit for each visible
row leaves a premium of at most `d-q`. First absorb the linear
errors into the shift from `t` to `t-32`. The two-site count
then shows that the excess away from the peak is at most `t/4`.
-/

open StabCode.Work.TotalGates

namespace StabCode.Work.PairProfile

variable {k e q L B z X d D : ℕ} (h : PairProfile k e q L B z X)
include h

theorem spread (he : e + q ≤ d) (hd : 3 * d ≤ 32 * k.sqrt + D)
    (ht : 8 * (D + 1038) ≤ k.sqrt) :
    Distribution ((k.sqrt : ℤ) - 32) (1000 * q) (1000 * L) (1000 * B) (1000 * X) := by
  have hp := h.part
  have hl := h.load
  have hx := h.next
  have hw := h.work
  have hq : 3 * X ≤ 7 * q := by omega
  have hu : (k.sqrt : ℤ) ^ 2 ≤ k := by exact_mod_cast Nat.sqrt_le' k
  have ha : (e : ℤ) + q ≤ 11 * k.sqrt := by omega
  have hb : (8304 : ℤ) ≤ k.sqrt := by omega
  have hj := h.joint
  zify [hp, hq] at hj
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · linarith only [h.capacity, hu, ha, hb, Nat.zero_le q]
  · linarith only [h.capped, hu, ha, hb, Nat.zero_le q]
  · linarith only [h.other, hu, ha, hb, Nat.zero_le q]
  linarith only [hj, hu, ha, hb, Nat.zero_le q]

theorem concentrated (he : e + q ≤ d) (hd : 3 * d ≤ 32 * k.sqrt + D)
    (ht : 8 * (D + 1038) ≤ k.sqrt) :
    4 * B ≤ k.sqrt ∧ 9 * k.sqrt ≤ d ∧ e ≤ 11 * k.sqrt := by
  have f := h.spread he hd ht
  have hs := f.concentrated
  have hq := f.many_rows
  have hl : 3000 * ((k.sqrt : ℤ) - 32) ≤ 1000 * L + 1000 * (B : ℤ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    nlinarith only [f.capped, Nat.zero_le (L * B), Nat.zero_le (B ^ 2)]
  have := h.work
  omega

/-- The parity and smallest-class cut with the visible
dimension included in the gate count. -/
theorem off_peak_total (he : e + q ≤ d) :
    1024 * k + 6 * (d + 3) * B ≤ 9 * (d + 3) ^ 2 + 129 * B ^ 2 + 2944 * e := by
  have hz := h.toCornerProfile.narrow
  have hw : 63 * L + 6 * B + 3 * z ≤ 18 * (d + 3) := by
    have := h.load
    have := h.parity
    omega
  have ht : 3 * z * (L - z) + 3 * z * z = 3 * z * L := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have hs : 4096 * (9 * k) ≤ (63 * L + 3 * z) ^ 2 + 4608 * B ^ 2 + 105984 * e := by
    linarith only [h.moment, h.cut, ht, sq_nonneg ((L : ℤ) - 3 * z)]
  have hu := Nat.sub_add_cancel (show 6 * B ≤ 18 * (d + 3) by omega)
  have hh := Nat.pow_le_pow_left (show 63 * L + 3 * z ≤ 18 * (d + 3) - 6 * B by omega) 2
  linarith only [hs, hh, congrArg (· ^ 2) hu, congrArg (· * B) hu]

/-- The linear error forces a linear allowance for all
excess away from the largest site. -/
theorem off_peak_le (he : e + q ≤ d) (hd : 3 * d ≤ 32 * k.sqrt + D)
    (ht : 8 * (D + 1038) ≤ k.sqrt) :
    B ≤ 4 * D + 1650 := by
  obtain ⟨hb, hl, hu⟩ := h.concentrated he hd ht
  have hh : 20 * k.sqrt + 129 * B ≤ 6 * (d + 3) := by omega
  have hr : 3 * (d + 3) + 32 * k.sqrt ≤ 65 * k.sqrt := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k.sqrt by omega)
  nlinarith only [h.off_peak_total he, Nat.mul_le_mul_right B hh, hu,
    Nat.mul_le_mul_right (3 * (d + 3) + 32 * k.sqrt) (show 3 * (d + 3) ≤
      32 * k.sqrt + (D + 9) by omega),
    Nat.mul_le_mul_right (D + 9) hr, Nat.sqrt_le' k,
    Nat.zero_le (k.sqrt * D), Nat.zero_le k.sqrt]

end StabCode.Work.PairProfile
