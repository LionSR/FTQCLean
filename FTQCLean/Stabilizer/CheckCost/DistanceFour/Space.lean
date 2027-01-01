/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.RankOptimum
import FTQCLean.Stabilizer.CheckCost.DistanceFour.Log
import FTQCLean.Stabilizer.CheckCost.DistanceFour.Grid

/-!
# Optimizing distance-four space over all binary stabilizers

These are two-sided estimates on the actual minimum redundancy.
The upper bounds are construction theorems. Extra sites needed
for nonmultiples of eight can be fixed in individual states.
-/

open Real F2.Tricolor F2.LineMatching

namespace StabCode

variable {n m r t : ℕ}

/-- A finite integral converse for the optimum. -/
theorem leastRank_four_more {a b c : ℕ} (hr : r < a + b + c)
    (hn : 3 * r < n) (ht : volume r a + volume r b + volume r c < 3 * n) :
    r < leastRank n 4 := by
  obtain ⟨S, hs, hd⟩ := leastRank_attained n 4
  rw [← hs]
  exact hd.more_checks hr (by simpa) (by simpa)

/-- Lower bound in natural units, with the logarithmic correction
as a function of the physical block size. -/
theorem leastRank_four_lower (n : ℕ) :
    log n + log (log n) / 2 ≤ leastRank n 4 * rate + log 2 + log rate / 2 := by
  obtain ⟨S, hs, hd⟩ := leastRank_attained n 4
  simpa [hs] using hd.four_log_log

theorem leastRank_four_log (n : ℕ) : log n ≤ leastRank n 4 * rate := by
  obtain ⟨S, hs, hd⟩ := leastRank_attained n 4
  simpa [hs] using hd.four_log

/-- Lift any matching, rounding down to boxes and padding the
last few sites. The additive loss is independent of the size. -/
theorem leastRank_four_matching (h : Size m r) (hn : n ≤ 8 * m) :
    leastRank n 4 ≤ r + 8 + n % 8 := by
  obtain ⟨S, hs, hd⟩ := four_matching h (n := n - n % 8) (by omega)
    (by rw [show n - n % 8 = 8 * (n / 8) by omega]; exact dvd_mul_right _ _)
  have hp := leastRank_pad (d := 4) (Nat.sub_le n (n % 8))
  have := leastRank_le hd
  omega

/-- In particular every factor of sixteen in capacity can be
bought with six checks. The two Pauli tag bits are shared. -/
theorem leastRank_four_sixteen (ht : 3 ≤ t) (hn : n ≤ 16 ^ t) (hd : 8 ∣ n) :
    leastRank n 4 ≤ 6 * t + 2 := by
  obtain ⟨S, hs, he⟩ := four_sixteen ht hn hd
  exact (leastRank_le he).trans hs

/-- Explicit check budget at every binary address length. -/
theorem leastRank_four_grid (ht : 9 ≤ t) (hn : n ≤ 2 ^ t) :
    2 * leastRank n 4 ≤ 3 * t + 7 + 2 * (n % 8) := by
  obtain ⟨S, hs, hd⟩ := four_grid ht (n := n - n % 8) (by omega)
    (by rw [show n - n % 8 = 8 * (n / 8) by omega]; exact dvd_mul_right _ _)
  have hp := leastRank_pad (d := 4) (Nat.sub_le n (n % 8))
  have := leastRank_le hd
  omega

end StabCode
