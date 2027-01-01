/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.DoubleLog
import FTQCLean.FT.Readout.Bounds.FiniteBudget

/-!
# One million data sites

The two cases have the same length. The constants below bound
the true minima in the direct readout model over all codes and
all allowed choices of generating set. No tables of codes or
external approximations are used.
-/

open PauliReadout F2.WeightFloor Finset

namespace EntropyPricingTests

private theorem choose_fast (n k : ℕ) :
    n.choose k = n.descFactorial k / k.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

/-- 64 checks suffice for an average of at most nine interactions
per data site. No code with that payload can have a peak of seven. -/
theorem sixty_four {A : ℕ} (ha : 64 ≤ A) :
    8 ≤ leastDegree 1048576 1048512 ∧ leastDegree 1048576 1048512 ≤ 9 ∧
    7501336 ≤ leastGates 1048576 1048512 A ∧ leastGates 1048576 1048512 A ≤ 9437184 := by
  have hb : 54 * 1048576 ≤ (64 : ℕ).choose 6 := by rw [choose_fast]; decide +kernel
  have hs : saving 64 5 = 725013 := by
    simp only [saving, sum_range_succ, sum_range_zero, choose_fast]
    decide +kernel
  have h := finite_pricing (n := 1048576) (u := 3) (by decide) (by decide) (by decide) hb ha 5
  rw [hs] at h
  norm_num at h
  omega

/-- 185 checks. Here the least peak load is determined exactly. -/
theorem one_eighty_five {A : ℕ} (ha : 185 ≤ A) :
    leastDegree 1048576 1048391 = 6 ∧
    5753939 ≤ leastGates 1048576 1048391 A ∧ leastGates 1048576 1048391 A ≤ 6291456 := by
  have hb : 45 * 1048576 ≤ (185 : ℕ).choose 4 := by rw [choose_fast]; decide +kernel
  have hs : saving 185 4 = 1072819 := by
    simp only [saving, sum_range_succ, sum_range_zero, choose_fast]
    decide +kernel
  have h := finite_pricing (n := 1048576) (u := 2) (by decide) (by decide) (by decide) hb ha 4
  rw [hs] at h
  norm_num at h
  omega

end EntropyPricingTests
