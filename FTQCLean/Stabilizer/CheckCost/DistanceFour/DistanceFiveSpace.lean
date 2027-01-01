/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.DistanceFour.SidonQuaternary

/-!
# A uniform two-error check budget

The least stabilizer rank for distance five costs at most twice
the rounded-up binary logarithm plus seven. At even length the
additive term is six, or four if the address width is odd. The
arithmetic includes an explicit lower cutoff and a separate
stronger cutoff for powers of two.
-/

namespace StabCode

variable {s n : ℕ}

/-- The smallest odd degree at least two beyond the block address
width. Binary coordinates cost twice this many checks. -/
def circleDegree (s : ℕ) := s + 2 + (s + 1) % 2

theorem circleDegree_odd (s : ℕ) : Odd (circleDegree s) := by
  rw [Nat.odd_iff]
  unfold circleDegree
  omega

theorem circleDegree_bounds (s : ℕ) : s + 2 ≤ circleDegree s ∧ circleDegree s ≤ s + 3 := by
  unfold circleDegree
  omega

private theorem space (hs : 15 ≤ s) : 100 * (s + 3) ^ 2 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ 2 s]
    nlinarith

private theorem grid (hs : 15 ≤ s) (hl : 2 ^ s < 2 * n) (hn : n ≤ 2 ^ s) :
    leastRank n 5 ≤ 2 * circleDegree s + n % 2 := by
  have hp := space hs
  have hh : 50 * (s + 3) ^ 2 < n := by omega
  have hb : 2 ^ (s + 2) ≤ 2 ^ circleDegree s :=
    Nat.pow_le_pow_right (by decide) (circleDegree_bounds s).1
  rw [pow_add, show 2 ^ 2 = 4 by rfl] at hb
  have hc := Nat.pow_le_pow_left (circleDegree_bounds s).2 2
  have hx : 180 ≤ (s + 3) ^ 2 := by nlinarith
  apply leastRank_five_circle (circleDegree_odd s)
  · omega
  have := F2.spare_le (circleDegree s ^ 2)
  omega

private theorem space_power (hs : 9 ≤ s) : 3 * (s + 3) ^ 2 ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [pow_succ 2 s]
    nlinarith

/-- Room for a commuting dyadic subfamily in the chosen circle. -/
theorem circleDegree_room (hs : 8 ≤ s) :
    circleDegree s ^ 2 < 2 ^ s ∧
      3 * (2 ^ s + circleDegree s ^ 2) ≤ 2 ^ circleDegree s + 1 := by
  rcases eq_or_lt_of_le hs with rfl | hs
  · decide
  have hp := space_power hs
  have hpos : 0 < 2 ^ s := by positivity
  have hc := Nat.pow_le_pow_left (circleDegree_bounds s).2 2
  refine ⟨by omega, ?_⟩
  have hb : 2 ^ (s + 2) ≤ 2 ^ circleDegree s :=
    Nat.pow_le_pow_right (by decide) (circleDegree_bounds s).1
  rw [pow_add, show 2 ^ 2 = 4 by rfl] at hb
  omega

/-- Powers of two from `256` onward require at most `2s+6` checks. -/
theorem leastRank_five_dyadic (hs : 8 ≤ s) :
    leastRank (2 ^ s) 5 ≤ 2 * circleDegree s := by
  exact leastRank_five_circle_pow (circleDegree_odd s) (circleDegree_room hs).1
    (circleDegree_room hs).2

/-- New uniform stabilizer bound with a six-bit even-length
overhead and a possible extra bit for odd length. -/
theorem leastRank_five_upper (hn : 8192 ≤ n) :
    leastRank n 5 ≤ 2 * circleDegree (Nat.clog 2 n) + n % 2 := by
  rcases eq_or_lt_of_le hn with he | he
  · subst n
    rw [show 8192 = 2 ^ 13 by rfl, Nat.clog_pow _ _ (by decide)]
    exact (leastRank_five_dyadic (by decide : 8 ≤ 13)).trans (Nat.le_add_right _ _)
  have hs : 14 ≤ Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr he
  have hu := Nat.le_pow_clog (by decide : 1 < 2) n
  rcases eq_or_lt_of_le hs with ht | ht
  · rw [← ht] at hu ⊢
    norm_num at hu
    exact leastRank_five_circle_shell (circleDegree_odd 14) (by norm_num [circleDegree]; omega)
      (by norm_num [circleDegree]; omega)
  apply grid ht _ hu
  have hp := Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
  rw [Nat.pred_eq_sub_one] at hp
  have hh : Nat.clog 2 n = Nat.clog 2 n - 1 + 1 := by omega
  conv_lhs => rw [hh, pow_succ]
  omega

theorem leastRank_five_linear (hn : 8192 ≤ n) :
    leastRank n 5 ≤ 2 * Nat.clog 2 n + 7 := by
  have := leastRank_five_upper hn
  have := circleDegree_bounds (Nat.clog 2 n)
  omega

end StabCode
