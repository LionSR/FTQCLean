/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.SilentPairs.Packing
import FTQCLean.Stabilizer.CheckCost.SilentPairs.Grid
import FTQCLean.Stabilizer.CheckCost.SilentPairs.Converse

/-!
# Certified check counts on a million physical sites

Three intervals of exact optima, with no assumption of purity.
The budget counts unordered pairs that some Pauli labeling can
make fail silently. All single-site errors must be corrected.
These intervals need not be maximal.
-/

open Finset F2.Tricolor

namespace StabCode

variable {b : ℕ}

/-- Sixteen groups of 62,500 sites. The allowed fraction of
vulnerable pairs can be as small as `62499 / 999999`. -/
theorem silentRank_million_24 (hl : 31249500000 ≤ b) (hu : b ≤ 200601778130) :
    silentRank 1000000 b = 24 := by
  have h₁ : 23 < silentRank 1000000 200601778130 := silentRank_more_dense (by decide)
  obtain ⟨S, hr, hd, hb⟩ := silent_balanced (m := 8) (s := 12) (w := 15625)
    (n := 1000000) sixteen (by decide) (by decide) (by decide)
  apply le_antisymm
  · exact (silentRank_le hd (by omega : #S.silentPairs ≤ b)).trans hr
  exact h₁.trans_le (silentRank_anti _ hu)

/-- Two equal groups. The odd local length of nineteen bits
is necessary for this particular capacity calculation. -/
theorem silentRank_million_23 (hl : 249999500000 ≤ b) (hu : b ≤ 433620000322) :
    silentRank 1000000 b = 23 := by
  have h₁ : 22 < silentRank 1000000 433620000322 := silentRank_more_dense (by decide)
  obtain ⟨S, hr, hd, hb⟩ := silent_balanced (m := 1) (s := 15) (w := 125000)
    (n := 1000000) two (by decide) (by decide) (by decide)
  apply le_antisymm
  · exact (silentRank_le hd (by omega : #S.silentPairs ≤ b)).trans hr
  exact h₁.trans_le (silentRank_anti _ hu)

/-- At the unconstrained endpoint twenty-two checks suffice,
and twenty-one cannot work. -/
theorem leastRank_million_three : leastRank 1000000 3 = 22 := by
  obtain ⟨S, hr, hd⟩ := dense_grid (n := 1000000) (s := 14) (by decide) (by decide)
  refine le_antisymm ((leastRank_le hd).trans hr) ?_
  rw [← silentRank_all (b := 499999500000) (by rw [Nat.choose_two_right])]
  exact silentRank_more_dense (r := 21) (by decide)

theorem silentRank_million_22 (hl : 499999500000 ≤ b) : silentRank 1000000 b = 22 := by
  rw [silentRank_all (by rw [Nat.choose_two_right]; exact hl), leastRank_million_three]

/-- Allow one pair in about 4,000 to be vulnerable. -/
theorem silentRank_million_sparse :
    24 ≤ silentRank 1000000 127500000 ∧ silentRank 1000000 127500000 ≤ 28 := by
  refine ⟨silentRank_more_dense (r := 23) (by decide), ?_⟩
  exact silentRank_sixteen (m := 3) (s := 2) (by decide) (by decide) (by decide)

end StabCode
