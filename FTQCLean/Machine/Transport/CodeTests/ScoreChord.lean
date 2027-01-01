/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CodeTests.RankDemand

/-!
# Near-full logical demand from two group counts

Group the cells into four times the check-weight parameter to control
the small-score end. Group into half the number of logical qubits for
the large-score end. Convex interpolation then charges the score
linearly up to an additive loss of eight times the weight parameter.
-/

open Real

namespace AtomArray.Transport

/-- A score floor below which the linear work bound is vacuous. -/
noncomputable def scoreFloor (k w : ℕ) : ℝ :=
  exp (-(k / (8 * (w : ℝ))) * log 2)

private theorem score_chord {a b D ε x m t : ℝ} (hab : a < b)
    (hl : a ≤ t) (hr : t ≤ b) (hD : 0 ≤ D)
    (ha : D * (exp ((a - x) / m * log 2) - ε) ≤ a)
    (hb : D * (exp ((b - x) / m * log 2) - ε) ≤ b) :
    D * (exp ((t - x) / m * log 2) - ε) ≤ t := by
  let p := (b - t) / (b - a)
  let q := (t - a) / (b - a)
  have hn : 0 < b - a := sub_pos.mpr hab
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hr) hn.le
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hl) hn.le
  have hs : p + q = 1 := by unfold p q; field_simp; ring
  have ht : p * a + q * b = t := by unfold p q; field_simp; ring
  have he := convexOn_exp.2 (Set.mem_univ ((a - x) / m * log 2))
    (Set.mem_univ ((b - x) / m * log 2)) hp hq hs
  have hid : p * ((a - x) / m * log 2) + q * ((b - x) / m * log 2) =
      (t - x) / m * log 2 := by
    calc
      _ = (p * a + q * b - (p + q) * x) / m * log 2 := by ring
      _ = _ := by rw [hs, ht, one_mul]
  simp only [smul_eq_mul, hid] at he
  linarith only [mul_le_mul_of_nonneg_left he hD, mul_le_mul_of_nonneg_left ha hp,
    mul_le_mul_of_nonneg_left hb hq, ht, congrArg (· * (D * ε)) hs]

/-- A bound by both one and a single exponential has an exact affine
majorant. It meets the exponential at zero traffic and at saturation. -/
theorem score_secant {q m t y : ℝ} (hq : 0 < q) (hm : 0 < m) (ht : 0 ≤ t)
    (hy : y ≤ 1) (h : exp ((q - t) / m * log 2) * y ≤ 1) :
    let ε := exp (-q / m * log 2)
    q / (1 - ε) * (y - ε) ≤ t := by
  intro ε
  have he : 0 < 1 - ε := sub_pos.mpr (exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos hq) hm)
      (log_pos (by norm_num))))
  have heq : q / (1 - ε) * (1 - ε) = q := div_mul_cancel₀ _ he.ne'
  rcases le_total q t with hqt | hqt
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub hy le_rfl)
      (div_nonneg hq.le he.le)).trans (heq.trans_le hqt)
  rw [mul_comm, ← le_div_iff₀ (exp_pos _), one_div, ← exp_neg, ← neg_mul,
    ← neg_div, neg_sub] at h
  refine (mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl)
    (div_nonneg hq.le he.le)).trans (score_chord hq ht hqt (by positivity) ?_ ?_)
  · rw [zero_sub, show exp (-q / m * log 2) = ε from rfl, sub_self, mul_zero]
  rw [sub_self, zero_div, zero_mul, exp_zero, heq]

private theorem score_half {a b : ℝ} (ha : 0 < a) (hb : b ≤ -a) :
    exp (b / a * log 2) ≤ 1 / 2 := by
  have h : b / a ≤ -1 := (div_le_iff₀ ha).mpr (by linarith only [hb])
  refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (log_nonneg (by norm_num)))).trans_eq ?_
  rw [neg_one_mul, exp_neg, exp_log (by norm_num : (0 : ℝ) < 2), one_div]

private theorem score_low {k w t y : ℝ} (hw : 0 < w) (hk : 8 * w < k)
    (ht : 0 ≤ t) (ht' : t ≤ (k - 8 * w) / 2)
    (hy : y ≤ exp ((t - (4 * w - 2 * w) * k / (4 * w)) / (4 * w) * log 2)) :
    (k - 8 * w) * (y - exp (-(k / (8 * w)) * log 2)) ≤ t := by
  have hD : 0 < k - 8 * w := sub_pos.mpr hk
  have he : (4 * w - 2 * w) * k / (4 * w) = k / 2 := by field_simp; ring
  rw [he] at hy
  refine (mul_le_mul_of_nonneg_left (sub_le_sub hy le_rfl) hD.le).trans ?_
  refine score_chord (by positivity : 0 < (k - 8 * w) / 2) ht ht' hD.le ?_ ?_
  · rw [show (0 - k / 2) / (4 * w) = -(k / (8 * w)) by ring, sub_self, mul_zero]
  have hh := score_half (by positivity : 0 < 4 * w)
    (by linarith : (k - 8 * w) / 2 - k / 2 ≤ -(4 * w))
  exact (mul_le_mul_of_nonneg_left ((sub_le_self _ (exp_pos _).le).trans hh) hD.le).trans_eq
    (by ring)

private theorem score_high {k w a t y : ℝ} (hw : 0 < w) (hk : 8 * w < k)
    (ha : 4 * w ≤ a) (ha' : 2 * a ≤ k) (ha'' : k ≤ 4 * a)
    (ht : (k - 8 * w) / 2 ≤ t) (ht' : t ≤ k - 8 * w)
    (hy : y ≤ exp ((t - (a - 2 * w) * k / a) / a * log 2)) :
    (k - 8 * w) * (y - exp (-(k / (8 * w)) * log 2)) ≤ t := by
  have hD : 0 < k - 8 * w := sub_pos.mpr hk
  have hp : 0 < a := by linarith
  have he : k - 8 * w ≤ (a - 2 * w) * k / a := by
    rw [le_div_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left ha'' hw.le]
  have he' : (k - 8 * w) / 2 + a ≤ (a - 2 * w) * k / a := by
    rw [le_div_iff₀ hp]
    linarith only [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr ha)]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub hy le_rfl) hD.le).trans ?_
  refine score_chord (by linarith) ht ht' hD.le ?_ ?_
  · have hh := score_half hp (by linarith only [he'] :
        (k - 8 * w) / 2 - (a - 2 * w) * k / a ≤ -a)
    exact (mul_le_mul_of_nonneg_left ((sub_le_self _ (exp_pos _).le).trans hh) hD.le).trans_eq
      (by ring)
  exact mul_le_of_le_one_right hD.le ((sub_le_self _ (exp_pos _).le).trans
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hp.le) (log_nonneg (by norm_num)))))

/-- **Two-scale bound.** The finite loss is independent of the
distance, gate charge, number of logical qubits and spare space. -/
theorem grouped_score_le {k w : ℕ} {t y : ℝ} (hw : 0 < w) (ht : 0 ≤ t) (hy : y ≤ 1)
    (hc : ∀ a : ℕ, 0 < a →
      y ≤ exp ((t - ((a : ℝ) - 2 * w) * k / a) / a * log 2)) :
    ((k - 8 * w : ℕ) : ℝ) * (y - scoreFloor k w) ≤ t := by
  by_cases hk : 8 * w < k
  · rw [Nat.cast_sub hk.le, Nat.cast_mul, Nat.cast_ofNat, scoreFloor]
    have hK : 8 * (w : ℝ) < k := by exact_mod_cast hk
    have hW : 0 < (w : ℝ) := by exact_mod_cast hw
    rcases le_total t (((k : ℝ) - 8 * w) / 2) with hl | hl
    · apply score_low hW hK ht hl
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc (4 * w) (by positivity)
    rcases le_total t ((k : ℝ) - 8 * w) with hr | hr
    · refine score_high (a := ((k / 2 : ℕ) : ℝ)) hW hK ?_ ?_ ?_ hl hr (hc _ (by omega))
      · exact_mod_cast (show 4 * w ≤ k / 2 by omega)
      · exact_mod_cast (show 2 * (k / 2) ≤ k by omega)
      exact_mod_cast (show k ≤ 4 * (k / 2) by omega)
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hK.le)
      ((sub_le_self _ (exp_pos _).le).trans hy)).trans hr
  simpa [Nat.sub_eq_zero_of_le (le_of_not_gt hk)] using ht

end AtomArray.Transport
