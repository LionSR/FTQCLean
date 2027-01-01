/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.Region

/-!
# A uniform choice of the two-site bounds

For `t = ⌊√k⌋ ≥ 65536` and total gate count `3k+d` with
`10.6t ≤ d ≤ 10.7t`, the off-peak projection has less than
`t/6` excess. The peak loses at most `t/180` units and the
smallest class exceeds `11t/12`.
-/

namespace StabCode.Work.PeakRegion

variable {t d k : ℕ}

private theorem off_peak (ht : 65536 ≤ t) (hl : 53 * t ≤ 5 * d) (hu : 10 * d ≤ 107 * t) :
    9 * (d + 3) ^ 2 + 129 * (t / 6) ^ 2 + 2944 * d <
      1024 * t ^ 2 + 6 * (d + 3) * (t / 6) := by
  have ha : 6 * (t / 6) ≤ t := by omega
  have hb : t ≤ 6 * (t / 6) + 5 := by omega
  nlinarith only [ht, hu, Nat.mul_le_mul_right t ht, Nat.mul_le_mul_right t hl,
    Nat.mul_le_mul_left d hb, Nat.pow_le_pow_left ha 2, Nat.pow_le_pow_left hu 2,
    Nat.zero_le (t / 6)]

private theorem high (ht : 65536 ≤ t) (hu : 10 * d ≤ 107 * t) :
    (3 * t - t / 180) ^ 2 + (t / 6) ^ 2 + 24 * d < 9 * t ^ 2 := by
  have ha : 6 * (t / 6) ≤ t := by omega
  have hb : 180 * (3 * t - t / 180) ≤ 539 * t + 179 := by omega
  nlinarith only [ht, hu, Nat.mul_le_mul_right t ht, Nat.pow_le_pow_left ha 2,
    Nat.pow_le_pow_left hb 2]

private theorem narrow (ht : 65536 ≤ t) (hu : 10 * d ≤ 107 * t) :
    let v := 11 * t / 12
    3 * v * (2 * (d + 3) - 7 * v) + 14 * (t / 6) ^ 2 + 252 * d < 42 * t ^ 2 := by
  intro v
  have ha : 6 * (t / 6) ≤ t := by omega
  have hb : 12 * v ≤ 11 * t := by unfold v; omega
  have hc : 60 * (2 * (d + 3) - 7 * v) ≤ 899 * t + 745 := by unfold v; omega
  nlinarith only [hu, ht, Nat.mul_le_mul_right t ht, Nat.pow_le_pow_left ha 2,
    Nat.mul_le_mul hb hc]

theorem uniform (ht : 65536 ≤ k.sqrt) (hl : 53 * k.sqrt ≤ 5 * d) (hu : 10 * d ≤ 107 * k.sqrt) :
    PeakRegion k d (k.sqrt / 6) (3 * k.sqrt - k.sqrt / 180) (11 * k.sqrt / 12) := by
  have hs := Nat.sqrt_le' k
  have hd : 10 * totalSlack k d ≤ k.sqrt := by unfold totalSlack; omega
  refine ⟨⟨by linarith only [hd, ht], by omega, ?_, ?_⟩, by omega, by omega, ?_, by omega⟩
  · exact (off_peak ht hl hu).trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _)
  · exact (high ht hu).trans_le (Nat.mul_le_mul_left _ hs)
  exact (narrow ht hu).trans_le (Nat.mul_le_mul_left _ hs)

end StabCode.Work.PeakRegion
