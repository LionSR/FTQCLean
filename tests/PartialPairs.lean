/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.FailurePrice.PairMillion
import FTQCLean.FT.Memory.MandatoryAnswer.Star
import FTQCLean.Stabilizer.CheckCost.PairLayer.FreePairs

/-!
# Regression checks for correction of part of the pair layer

Both exact and interval estimates, including a low-rank star,
a million-site reliability target, and the sharp all-rate switch
in the tail of a 1366-site memory.
-/

open StabCode StabCode.Memory IsLocalStochastic

namespace PartialPairTests

example : layerRank (2 ^ 20) 1 1747 = 22 :=
  layerRank_free (s := 20) (by decide) (by decide) (by decide) (by decide) (by decide)

example : layerRank 1000000 1 4005 = 22 := MillionPriority.free le_rfl

example : MillionPriority.Profile 90 4005 22 22 38 := MillionPriority.ninety

example : MillionPriority.Profile 10698 57218253 29 32 51 := MillionPriority.large

example : MillionPairs.Band 3280613 25 28 := MillionPairs.medium

example : MillionPairs.Band 15199100717 37 40 := MillionPairs.largest

example : answerRank 1000000 (1 / 100000000) (499999495996 / 10000000000000000) = 22 := by
  have h := MillionPairs.ninety _ (by norm_num) le_rfl
  have ht : pairTarget 1000000 (1 / 100000000) 4004 = 499999495996 / 10000000000000000 := by
    rw [pairTarget, MillionPairs.pairs]
    norm_num
  rw [ht] at h
  exact le_antisymm h.2 h.1

example : layerRank 1366 1 1365 = 13 :=
  layerRank_star_perfect (r := 6) (n := 1365) (by decide) (by decide) le_rfl

example : 14 ≤ layerRank 1366 1 1366 := by
  have h := layerRank_star_iff (r := 6) (n := 1365) (b := 1366) (by decide) (by decide)
    (by rw [Nat.choose_two_right]; decide)
  exact Nat.lt_of_not_ge (fun hh => (by decide : ¬1366 ≤ 1365) (h.mp hh))

example : 16384 = 2 * 2 ^ layerRank 1366 1 1365 :=
  star_double (r := 6) (n := 1365) (by decide) (by decide)

example {S : StabCode (Fin 1366)} (h : S.LayerBudget 1 684)
    (hr : S.rank ≤ 13) : ∃ z ∈ S.hat, Symp.weight z = 1 := by
  by_contra! hf
  have hw : 2 ^ S.rank ≤ 8192 := Nat.pow_le_pow_right (by decide) hr
  have := h.without_fixed (by simp) (by rw [Fintype.card_fin]; omega) hf
  rw [Fintype.card_fin] at this
  omega

example {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) :
    answerRank 1366 (1 / 1000) δ ≤ 13 ↔ 273 / 400 ≤ δ := by
  have h := answerRank_star_iff (r := 6) (n := 1365) (by decide) (by decide)
    (p := 1 / 1000) (by norm_num) (by norm_num) h₀ h₁
  norm_num [pairPrice, Nat.choose_two_right, min_def] at h
  exact h

end PartialPairTests
