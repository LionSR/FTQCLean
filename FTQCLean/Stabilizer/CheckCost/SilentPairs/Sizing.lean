/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.SilentPairs.Converse
import FTQCLean.Stabilizer.CheckCost.SilentPairs.Grid
import FTQCLean.Stabilizer.CheckCost.DistanceFour.Space

/-!
# Explicit sizing at any silent-pair budget

Let `q` be one plus the permitted average degree, capped at
the block size. Use `2t` local bits for the largest `4^t ≤ q`,
and an even number of matching labels for the groups. Only
`log(n/q)` enters the square-root loss. This matters when the
number of groups grows much more slowly than the block size.
-/

open Real F2.Triangles F2.Tricolor

namespace StabCode

variable {n b r t m : ℕ} {q L : ℝ}

private theorem local_bits (hn : 0 < n) (h : Size (2 * m) r)
    (hc : n ≤ 2 * m * 4 ^ t) (hb : (4 : ℝ) ^ t ≤ pairScale n b) :
    silentRank n b ≤ r + 2 * t + 15 := by
  rcases t with _ | _ | t
  · have hh := leastRank_four_matching h (n := n) (by norm_num at hc; omega)
    have := silentRank_anti n (Nat.zero_le b)
    rw [silentRank_zero] at this
    omega
  · have hh := leastRank_four_matching h (n := n) (by norm_num at hc; omega)
    have := silentRank_anti n (Nat.zero_le b)
    rw [silentRank_zero] at this
    omega
  have hh := (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)).trans (pairScale_upper n b)
  have := silentRank_grid h hc (b := b) (by exact_mod_cast hh)
  omega

private theorem choose_grid (hn : 0 < n) (b : ℕ) :
    ∃ t m : ℕ, (4 : ℝ) ^ t ≤ pairScale n b ∧ n ≤ 2 * m * 4 ^ t ∧
      0 < m ∧ (2 : ℝ) * m ≤ 6 * (n / pairScale n b) := by
  let q := pairScale n b
  have h₁ : 1 ≤ q := pairScale_ge hn b
  have h₂ : q ≤ n := pairScale_le _ _
  have hp : 0 < q := by linarith
  have hl : 1 ≤ (n : ℝ) / q := (one_le_div hp).mpr h₂
  obtain ⟨t, ht, hu⟩ := exists_nat_pow_near h₁ (by norm_num : (1 : ℝ) < 4)
  let m := ⌈2 * (n / q)⌉₊
  have hm : 2 * (n / q) ≤ (m : ℝ) := Nat.le_ceil _
  have hm' : (m : ℝ) < 2 * (n / q) + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨t, m, ht, ?_, Nat.cast_pos (α := ℝ) |>.mp (by linarith), by linarith⟩
  have ha : (n : ℝ) ≤ 2 * m * 4 ^ t := by
    rw [pow_succ] at hu
    have hh := mul_le_mul_of_nonneg_left hu.le
      (by positivity : 0 ≤ (n : ℝ) / q)
    rw [div_mul_cancel₀ _ hp.ne'] at hh
    linarith [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (4 : ℝ) ^ t)]
  exact_mod_cast ha

private theorem local_charge (h : (4 : ℝ) ^ t ≤ q) :
    2 * t * rate ≤ (1 - gap) * log q := by
  have hh := log_le_log (by positivity) h
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, log_pow, Nat.cast_ofNat] at hh
  have := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr gap_lt.le)
  linarith only [this, congrArg (fun v => (t : ℝ) * v) gap_log]

private theorem matching_charge (hL : 0 ≤ L) (hm : 0 < m) (hh : log m ≤ L + 2) :
    ∃ r, Size m r ∧ (r : ℝ) * rate ≤
      L + penalty * √(L / rate) + log (L + 1) + 38 := by
  obtain ⟨r, hs, he⟩ := sized m
  have ha := rate_pos
  have hp := penalty_pos
  have hx : √(log m / rate) ≤ √(L / rate) + 2 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, (div_le_iff₀ ha).mpr ?_⟩
    nlinarith [sq_scale hL, rate_lower, mul_nonneg (sqrt_nonneg (L / rate)) ha.le]
  have ht := log_le_log (by linarith [log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast hm)])
    (show log m + 1 ≤ 3 * (L + 1) by linarith)
  rw [log_mul (by norm_num) (by positivity)] at ht
  exact ⟨r, hs, by linarith [mul_le_mul_of_nonneg_left hx hp.le, penalty_upper,
    log_three_lt_d9]⟩

/-- **Uniform upper bound.** The subleading loss depends only
on the ratio between the block size and effective group size. -/
theorem silentRank_upper (hn : 0 < n) (b : ℕ) :
    (silentRank n b : ℝ) * rate ≤ log n - gap * log (pairScale n b) +
      penalty * √(log (n / pairScale n b) / rate) +
      log (log (n / pairScale n b) + 1) + 48 := by
  obtain ⟨t, m, ht, hc, hm, hh⟩ := choose_grid hn b
  have hp : 0 < pairScale n b := lt_of_lt_of_le (by norm_num) (pairScale_ge hn b)
  have hL := log_nonneg ((one_le_div hp).mpr (pairScale_le n b))
  have hl : log ((2 * m : ℕ) : ℝ) ≤ log (n / pairScale n b) + 2 := by
    push_cast
    have h := log_le_log (by positivity) hh
    rw [log_mul (by norm_num : (6 : ℝ) ≠ 0) (by positivity), show (6 : ℝ) = 2 * 3 by norm_num,
      log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)] at h
    linarith [log_two_lt_d9, log_three_lt_d9]
  obtain ⟨r, hs, he⟩ := matching_charge hL (by positivity) hl
  have hr : (silentRank n b : ℝ) ≤ r + 2 * (t : ℝ) + 15 := by
    exact_mod_cast local_bits hn hs hc ht
  have hx := log_div (by positivity : (n : ℝ) ≠ 0) hp.ne'
  linarith only [he, hx, local_charge ht, mul_le_mul_of_nonneg_right hr rate_pos.le, rate_upper]

end StabCode
