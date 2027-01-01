/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.SilentPairs.Bound
import FTQCLean.Stabilizer.CheckCost.SilentPairs.Rank
import FTQCLean.Binary.Tricolor.Sizing

/-!
# Converse expressed in physical length and pair budget

The all-label argument is strong enough to replace the logical
length by the physical one with no additive penalty. The
effective group size `q` is one plus the allowed average degree
of the graph of vulnerable supports, capped at the block size.
-/

open Finset Real F2.Triangles F2.Tricolor

namespace StabCode

variable {n k r b : ℕ} {q : ℝ}

/-- Average degree budget plus one, accounting for the
absolute cap of `n.choose 2` unordered pairs. -/
noncomputable def pairScale (n b : ℕ) : ℝ := min (n : ℝ) (1 + 2 * b / n)

theorem pairScale_le (n b : ℕ) : pairScale n b ≤ n := min_le_left _ _

theorem pairScale_ge (hn : 0 < n) (b : ℕ) : 1 ≤ pairScale n b :=
  le_min (by exact_mod_cast hn) (by exact le_add_of_nonneg_right (by positivity))

theorem pairScale_upper (n b : ℕ) : (n : ℝ) * pairScale n b ≤ 2 * b + n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hh := mul_le_mul_of_nonneg_left (min_le_right (n : ℝ) (1 + 2 * b / n)) hp.le
  rw [mul_add, mul_one, mul_div_cancel₀ _ hp.ne', add_comm (n : ℝ)] at hh
  exact hh

theorem pairScale_lower (hn : 0 < n) {a : ℕ} (hb : a ≤ b) (ha : a ≤ n.choose 2) :
    2 * (a : ℝ) + n ≤ n * pairScale n b := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [pairScale, mul_min_of_nonneg _ _ hp.le]
  apply le_min
  · exact_mod_cast (show 2 * a + n ≤ n * n from by
      rw [Nat.choose_two_right] at ha
      have hh : n * (n - 1) + n = n * n := by
        rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hn)]
      omega)
  rw [mul_add, mul_one, mul_div_cancel₀ _ hp.ne']
  linarith [Nat.cast_le (α := ℝ) |>.mpr hb]

private theorem low_payload (hn : 0 < n) (hr : n < 2 * r) :
    log n ≤ r * rate := by
  by_cases hh : n = 1
  · simp [hh, mul_nonneg (Nat.cast_nonneg _) rate_pos.le]
  have h₀ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have h₁ : (n : ℝ) + 1 ≤ 2 * r := by exact_mod_cast (show n + 1 ≤ 2 * r by omega)
  have h₂ := log_le_sub_one_of_pos (by positivity : 0 < (n : ℝ) / 2 ^ 2)
  rw [log_div (by positivity) (by positivity), log_pow, Nat.cast_ofNat] at h₂
  linarith [log_two_lt_d9, mul_le_mul_of_nonneg_left rate_lower.le (Nat.cast_nonneg r)]

private theorem high_payload (hn : 0 < n) (hk : n ≤ 2 * k) (hk' : k ≤ n)
    (hc : 2 * (b : ℝ) + n ≤ n * q) (hq : 1 ≤ q)
    (h : (1 + gap) * log (3 * k) ≤ r * rate + gap * log (6 * k + 18 * b)) :
    log n - gap * log q ≤ r * rate := by
  have hp : 0 < k := by omega
  have hq' : 0 < q := by linarith
  have hl : (3 / 2 : ℝ) * n ≤ 3 * k := by
    linarith [show (n : ℝ) ≤ 2 * k by exact_mod_cast hk]
  have hu : 6 * (k : ℝ) + 18 * b ≤ 3 ^ 2 * (n * q) := by
    linarith [Nat.cast_le (α := ℝ) |>.mpr hk', Nat.cast_nonneg (α := ℝ) k]
  have h₁ := log_le_log (by positivity) hl
  have h₂ := log_le_log (by positivity) hu
  rw [log_mul (by norm_num) (by positivity), log_div (by norm_num) (by norm_num)] at h₁
  rw [log_mul (by positivity) (by positivity), log_pow, Nat.cast_ofNat,
    log_mul (by positivity) hq'.ne'] at h₂
  have hg := gap_pos
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1 + gap)
  have h₄ := mul_le_mul_of_nonneg_left h₂ hg.le
  have ht : gap * (log 2 + log 3) ≤ log 3 - log 2 := by
    have := mul_le_mul_of_nonneg_right gap_upper.le
      (by linarith [log_two_gt_d9, log_three_gt_d9] : 0 ≤ log 2 + log 3)
    linarith [log_two_lt_d9, log_three_gt_d9]
  linarith only [ht, h₃, h₄, h]

/-- The leading interpolation bound is a finite inequality
with no error term on the lower side. -/
theorem silentRank_lower (hn : 0 < n) (b : ℕ) :
    log n - gap * log (pairScale n b) ≤ silentRank n b * rate := by
  obtain ⟨S, hr, hd, hb⟩ := silentRank_attained n b
  have he := S.rank_add_numLogical
  rw [Fintype.card_fin] at he
  rw [← hr]
  rcases lt_or_ge n (2 * S.rank) with h | h
  · exact (sub_le_self _ (mul_nonneg gap_pos.le
      (log_nonneg (pairScale_ge hn b)))).trans (low_payload hn h)
  have hu := S.silentPairs_le
  rw [Fintype.card_fin] at hu
  exact high_payload hn (by omega) (by omega) (pairScale_lower hn hb hu)
    (pairScale_ge hn b) (hd.silent_log (by omega))

/-- Finite converse convenient for computing certified integer
bounds by binary search. -/
theorem silentRank_more
    (h : (2 ^ r) ^ 45 * (6 * n + 18 * b) ^ 4 < (3 * (n - r)) ^ 53) :
    r < silentRank n b := by
  by_contra! hr
  obtain ⟨S, hs, hd, hb⟩ := silentRank_iff.mp hr
  have he := S.rank_add_numLogical
  rw [Fintype.card_fin] at he
  apply h.not_ge
  refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left 3
    (show n - r ≤ S.numLogical by omega)) 53).trans (hd.silent_integer.trans ?_)
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hs) _)
    (Nat.pow_le_pow_left (by omega) _)

end StabCode
