/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.DistanceFourVolume

/-!
# Minimum number of independent checks for detecting triples

These finite-length converses allow arbitrary degeneracy. The
comparison in each statement is the ordinary one-error packing
inequality, which by itself permits the smaller number of checks.
-/

open Finset F2.LineMatching

namespace DistanceFourTests

private theorem choose_fast (n k : ℕ) :
    n.choose k = n.descFactorial k / k.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]

theorem thousand {S : StabCode (Fin 1000)} (h : S.DistGE 4) :
    14 ≤ S.rank ∧ 3 * 1000 + 1 ≤ 2 ^ 12 := by
  refine ⟨h.more_checks (r := 13) (a := 4) (b := 5) (c := 5) (by decide)
    (by simp) ?_, by decide⟩
  simp only [Fintype.card_fin, volume, sum_range_succ, sum_range_zero, choose_fast]
  decide +kernel

theorem million {S : StabCode (Fin 1000000)} (h : S.DistGE 4) :
    25 ≤ S.rank ∧ 3 * 1000000 + 1 ≤ 2 ^ 22 := by
  refine ⟨h.more_checks (r := 24) (a := 8) (b := 8) (c := 9) (by decide)
    (by simp) ?_, by decide⟩
  simp only [Fintype.card_fin, volume, sum_range_succ, sum_range_zero, choose_fast]
  decide +kernel

theorem trillion {S : StabCode (Fin 1000000000000)} (h : S.DistGE 4) :
    47 ≤ S.rank ∧ 3 * 1000000000000 + 1 ≤ 2 ^ 42 := by
  refine ⟨h.more_checks (r := 46) (a := 15) (b := 16) (c := 16) (by decide)
    (by simp) ?_, by decide⟩
  simp only [Fintype.card_fin, volume, sum_range_succ, sum_range_zero, choose_fast]
  decide +kernel

end DistanceFourTests
