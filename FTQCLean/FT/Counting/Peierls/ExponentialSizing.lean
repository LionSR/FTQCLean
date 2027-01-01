/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Inverting a linear prefactor times exponential decay

For `C ≥ 3` and `t > 1`, the distances `d ≥ 2` satisfying `C d ≤ t^d`
form a nonempty upper interval. Its left endpoint can be certified by
testing just two consecutive integers.

Put `g = log t` and `M = max 1 (log C - log g)`. The minimum distance,
in units of `1/g`, lies between `M + log M` and
`M + log M + log 2 + g`, subject to the minimum physical distance of
two. This gives the leading constant and logarithmic correction even
when the decay parameter varies.
-/

open Filter Real

namespace ExponentialSizing

variable {C t : ℝ} {d j : ℕ}

def Fits (C t : ℝ) (d : ℕ) : Prop := 2 ≤ d ∧ C * d ≤ t ^ d

theorem exists_fit (ht : 1 < t) (C : ℝ) : ∃ d, Fits C t d := by
  have ht0 : 0 < t := by linarith
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (inv_pos.mpr ht0).le
    (inv_lt_one_of_one_lt₀ ht)).const_mul C
  rw [mul_zero] at lim
  obtain ⟨d,hd,h⟩ := ((eventually_ge_atTop 2).and
    (lim.eventually (gt_mem_nhds zero_lt_one))).exists
  refine ⟨d,hd,?_⟩
  simp only [pow_one,inv_pow,← div_eq_mul_inv,← mul_div_assoc] at h
  exact (div_le_one (by positivity)).mp h.le

theorem Fits.one_le (fit : Fits C t d) (hC : 3 ≤ C) (ht : 1 < t) :
    1 ≤ d * log t := by
  have hd : (2 : ℝ) ≤ d := by exact_mod_cast fit.1
  have ht0 : 0 < t := by linarith
  have h : exp 1 ≤ t ^ d := by
    refine le_trans ?_ fit.2
    nlinarith [exp_one_lt_d9]
  rwa [← log_le_log_iff (exp_pos _) (by positivity), log_exp, log_pow] at h

/-- Once the test is passed the error bound decreases. The condition
on the prefactor keeps the increasing part of the curve outside the
certified set. -/
theorem Fits.succ (fit : Fits C t d) (hC : 3 ≤ C) (ht : 1 < t) : Fits C t (d + 1) := by
  have ht0 : 0 < t := by linarith
  have step : (d : ℝ) + 1 ≤ d * t := by
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos ht0) (Nat.cast_nonneg d)
    linarith [fit.one_le hC ht]
  refine ⟨fit.1.trans (Nat.le_succ _),?_⟩
  rw [Nat.cast_succ,pow_succ]
  exact (mul_le_mul_of_nonneg_left step (by linarith : 0 ≤ C)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right fit.2 ht0.le)

theorem Fits.mono (fit : Fits C t d) (hC : 3 ≤ C) (ht : 1 < t) (hdj : d ≤ j) :
    Fits C t j := by
  induction j,hdj using Nat.le_induction with
  | base => exact fit
  | succ _ _ ih => exact ih.succ hC ht

theorem minimal (hC : 3 ≤ C) (ht : 1 < t) (prev : ¬Fits C t (d - 1))
    (fit : Fits C t j) : d ≤ j := by
  by_contra hn
  exact prev (fit.mono hC ht (by omega))

/-- The logarithmic term used for both the lower and upper estimates. -/
noncomputable def demand (C t : ℝ) := max 1 (log C - log (log t))

private theorem log_test (hC : 3 ≤ C) (ht : 1 < t) (hd : 2 ≤ d) :
    Fits C t d ↔ log C - log (log t) + log (d * log t) ≤ d * log t := by
  have hC0 : 0 < C := by linarith
  have ht0 : 0 < t := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hg := log_pos ht
  rw [Fits,and_iff_right hd,← log_le_log_iff (by positivity) (by positivity),
    log_pow,log_mul hC0.ne' hd0.ne',log_mul hd0.ne' hg.ne']
  ring_nf

/-- **Two-sided distance law.** At most `log 2 / log t + 1` sites
separate the two continuous predictions. The lower bound concerns
the sufficient test alone. -/
theorem distance_bounds (hC : 3 ≤ C) (ht : 1 < t) (fit : Fits C t d)
    (prev : ¬Fits C t (d - 1)) :
    let g := log t
    let M := demand C t
    max (2 * g) (M + log M) ≤ d * g ∧
      d * g ≤ max (2 * g) (M + log M + log 2 + g) := by
  let M := demand C t
  have hm : 1 ≤ M := le_max_left _ _
  have hcmp : log C - log (log t) ≤ M := le_max_right _ _
  have hg := log_pos ht
  have hd := fit.1
  have hx := fit.one_le hC ht
  have hf := (log_test hC ht hd).mp fit
  have hmx : M ≤ d * log t := max_le hx (by linarith [log_nonneg hx])
  constructor
  · refine max_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hg.le) ?_
    by_cases h : log C - log (log t) ≤ 1
    · have he : demand C t = 1 := max_eq_left h
      simpa only [he,log_one,add_zero] using hx
    · have he : demand C t = log C - log (log t) := max_eq_right (le_of_not_ge h)
      refine le_trans ?_ hf
      exact add_le_add he.le (log_le_log (by linarith : 0 < M) hmx)
  · by_cases h : d = 2
    · subst d
      push_cast
      exact le_max_left _ _
    apply le_max_of_le_right
    have hn : 2 ≤ d - 1 := by omega
    let y := ((d - 1 : ℕ) : ℝ) * log t
    have hy : 0 < y := by unfold y; positivity
    have hy1 : y < log C - log (log t) + log y :=
      lt_of_not_ge (mt (log_test hC ht hn).mpr prev)
    have hy2 : y ≤ 2 * M := by
      have hlog := log_le_sub_one_of_pos (show 0 < y / 2 by positivity)
      rw [log_div hy.ne' (by norm_num)] at hlog
      linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hy3 := log_le_log hy hy2
    rw [log_mul (by norm_num) (by linarith : M ≠ 0)] at hy3
    have hxy : (d : ℝ) * log t = y + log t := by
      unfold y
      rw [Nat.cast_sub (by omega : 1 ≤ d)]
      push_cast
      ring
    change (d : ℝ) * log t ≤ M + log M + _ + _
    linarith

end ExponentialSizing
