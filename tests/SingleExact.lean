/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.SinglePurity
import FTQCLean.FT.Memory.BlockSize.SingleExact

/-!
# Exact single-error block budgets

The formulas run on whole numbers, including irregular block
lengths at which perfect purity is impossible and budgets close
to powers of two.
-/

open StabCode StabCode.Memory

namespace SingleExactTests

example : leastRank 5 3 = 4 ∧ leastRank 6 3 = 5 ∧ leastRank 7 3 = 6 ∧ leastRank 8 3 = 5 := by
  simp only [leastRank_three]
  decide +kernel

example : ¬ ∃ S : StabCode (Fin 6), S.rank ≤ 5 ∧ S.DistGE 3 ∧ ¬ S.IsDegenerateFor 1 := by
  rw [pure_single_iff (by decide)]
  decide +kernel

example : leastRank 37 3 = 7 ∧ leastRank 38 3 = 7 ∧ leastRank 39 3 = 8 ∧
    leastRank 40 3 = 7 ∧ leastRank 41 3 = 8 ∧ leastRank 42 3 = 8 := by
  simp only [leastRank_three]
  decide +kernel

example : leastRank 82 3 = 9 ∧ leastRank 83 3 = 9 ∧ leastRank 84 3 = 9 ∧
    leastRank 85 3 = 8 := by
  simp only [leastRank_three]
  decide +kernel

example : singleSize 1 = 5 ∧ singleSize 2 = 8 ∧ singleSize 3 = 8 ∧
    singleSize 4 = 10 ∧ singleSize 5 = 11 ∧ singleSize 6 = 12 := by decide +kernel

example : singleSize 1000 = 1012 ∧ singleSize 1000000 = 1000022 ∧
    singleSize 1000000000000 = 1000000000042 := by decide +kernel

example : densitySize 2 = 12 ∧ densitySize 3 = 21 ∧ densitySize 10 = 80 ∧
    densitySize 34 = 341 ∧ densitySize 390 = 5461 := by decide +kernel

example : densitySize 100 = 1200 ∧ densitySize 1000 = 16000 ∧
    densitySize 10000 = 200000 ∧ densitySize 1000000 = 27000000 ∧
    densitySize 1000000000000 = 48000000000000 := by decide +kernel

example {B : Type*} [DecidableEq B] (block : Fin 1000000 → B) (n : ℕ) :
    (∃ m ≤ n, Stores m 1000 block (1 / 100000000) (1 / 10000)) ↔ 1012 ≤ n := by
  have hs : singleSize 1000 = 1012 := by decide +kernel
  rw [within_single_iff (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [hs, Nat.choose_two_right]; norm_num), hs]

example {B : Type*} [DecidableEq B] (block : Fin 1000000 → B) :
    minimumBlock 100 block (1 / 100000000) (1 / 10000) = 1200 := by
  have hs : densitySize 100 = 1200 := by decide +kernel
  rw [← hs]
  exact (minimumBlock_single (block := block) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [hs, Nat.choose_two_right]; norm_num)).2

example {B : Type*} [DecidableEq B] (block : Fin 1000000 → B) :
    minimumBlock 1000 block (1 / 10000000000) (1 / 100000) = 16000 := by
  have hs : densitySize 1000 = 16000 := by decide +kernel
  rw [← hs]
  exact (minimumBlock_single (block := block) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [hs, Nat.choose_two_right]; norm_num)).2

example : singleRank 12 = 6 ∧ singleRank 21 = 6 ∧ singleRank 80 = 8 ∧
    singleRank 341 = 10 ∧ singleRank 1200 = 12 ∧ singleRank 5461 = 14 ∧
    singleRank 16000 = 16 ∧ singleRank 27000000 = 27 ∧ singleRank 48000000000000 = 48 := by
  decide +kernel

end SingleExactTests
