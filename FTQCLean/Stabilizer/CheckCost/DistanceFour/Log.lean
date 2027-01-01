/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.WeightFloor.ThirdLayer
import FTQCLean.Stabilizer.CheckCost.DistanceFour.Volume
import FTQCLean.Stabilizer.Hilbert.Detection

/-!
# A positive log-log correction to the distance-four check cost

An explicit refinement for binary stabilizer codes, without a
nondegeneracy or positive-rate hypothesis. In natural units,

`log n + log(r+1)/2 ≤ r H(1/3) + log 2`.

Substituting the first-order rank bound into the logarithm
costs only a constant. This is a converse, with no assumption
of a matching second-order construction.
-/

open F2.Tricolor F2.LineMatching Real Finset

namespace F2.LineMatching

private theorem three_le_volume {r : ℕ} (h : 5 ≤ r) : 3 * r ≤ volume r 3 := by
  induction r, h using Nat.le_induction with
  | base => decide +kernel
  | succ r hr ih =>
    have hh : 3 ≤ volume r 2 :=
      (by decide +kernel : 3 ≤ volume 2 2).trans (volume_mono (by omega) le_rfl)
    rw [volume_step r 2, show 2 + 1 = (3 : ℕ) from rfl]
    omega

theorem Fits.two_layers {n r : ℕ} (h : Fits n r) (hr : 6 ≤ r) :
    n ≤ 2 * r.choose (r / 3) := by
  let a := r / 3 + 1
  have ht := h a a a (by unfold a; omega)
  have hv := (three_le_volume (by omega : 5 ≤ r)).trans
    (volume_mono le_rfl (show 3 ≤ a by unfold a; omega))
  have hc : volume r a ≤ 2 * r.choose (r / 3) := by
    unfold a volume
    rw [sum_range_succ]
    have := third_prefix (by omega : 3 * (r / 3) ≤ r)
    omega
  omega

theorem Fits.square {n r : ℕ} (h : Fits n r) (hr : 6 ≤ r) :
    ((r : ℝ) + 1) * n ^ 2 ≤ (2 * exp (r * rate)) ^ 2 := by
  have hv : (n : ℝ) ≤ 2 * r.choose (r / 3) := by exact_mod_cast h.two_layers hr
  calc
    _ ≤ ((r : ℝ) + 1) * (2 * r.choose (r / 3) : ℝ) ^ 2 := by gcongr
    _ = 2 ^ 2 * (((r : ℝ) + 1) * (r.choose (r / 3) : ℝ) ^ 2) := by ring
    _ ≤ 2 ^ 2 * exp (r * rate) ^ 2 :=
      mul_le_mul_of_nonneg_left (third_term (by omega)) (by norm_num)
    _ = _ := (mul_pow _ _ _).symm

end F2.LineMatching

namespace StabCode.DistGE

variable {ι : Type*} [Fintype ι] {S : StabCode ι}

/-- A square-root improvement over the exponential converse. -/
theorem four_square (h : S.DistGE 4) :
    ((S.rank : ℝ) + 1) * (Fintype.card ι : ℝ) ^ 2 ≤ (2 * exp (S.rank * rate)) ^ 2 := by
  rcases le_or_gt 6 S.rank with hr | hr
  · exact (Symp.four_volume (distGE_iff_symp.mp h)).square hr
  have hn : Fintype.card ι = S.rank := by
    have := S.rank_add_numLogical
    by_contra he
    have := singleton_bound (δ := 3) (by omega) h
    omega
  rw [hn, exp_natCast_mul, mul_pow, ← pow_mul, mul_comm S.rank, pow_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by norm_num) exp_rate_sq S.rank) (by norm_num : (0 : ℝ) ≤ 2 ^ 2))
  interval_cases S.rank <;> norm_num

/-- **Logarithmic refinement.** Every additional factor of four
in the check count adds another bit to the required information
after allowing for the change of exponential base. -/
theorem four_log_second (h : S.DistGE 4) :
    log (Fintype.card ι) + log (S.rank + 1 : ℝ) / 2 ≤ S.rank * rate + log 2 := by
  rcases isEmpty_or_nonempty ι with hi | hi
  · have hz : S.rank = 0 := by have := S.rank_le_card; simp_all
    simp [hz, (log_pos (by norm_num : (1 : ℝ) < 2)).le]
  have he := log_le_log (by positivity) h.four_square
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_mul (by norm_num) (by positivity), log_exp] at he
  push_cast at he
  linarith

/-- A penalty expressed purely as a function of the physical
length, including half the log of its log. -/
theorem four_log_log (h : S.DistGE 4) :
    log (Fintype.card ι) + log (log (Fintype.card ι)) / 2 ≤
      S.rank * rate + log 2 + log rate / 2 := by
  rcases le_or_gt (Fintype.card ι) 1 with hn | hn
  · have hl : log (Fintype.card ι) = 0 := by interval_cases Fintype.card ι <;> norm_num
    have hr : 1 / 4 ≤ rate := by
      have he := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
      rw [log_div (by norm_num) (by norm_num)] at he
      rw [rate_eq]
      linarith [log_pos (by norm_num : (1 : ℝ) < 2)]
    have hh := log_le_log (by norm_num) hr
    rw [log_div (by norm_num) (by norm_num), log_one,
      show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow] at hh
    rw [hl, log_zero]
    push_cast at hh
    linarith [mul_nonneg (Nat.cast_nonneg S.rank) rate_pos.le]
  have ht : log (Fintype.card ι) ≤ (S.rank + 1 : ℝ) * rate :=
    h.four_log.trans (mul_le_mul_of_nonneg_right (by linarith) rate_pos.le)
  have he := log_le_log (log_pos (by exact_mod_cast hn)) ht
  rw [log_mul (by positivity) rate_pos.ne'] at he
  linarith [h.four_log_second]

end StabCode.DistGE
