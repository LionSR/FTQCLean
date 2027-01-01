/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.Sizing
import FTQCLean.Stabilizer.CheckCost.DistanceFour.Space

/-!
# Sharp leading redundancy for distance four

For `L = log n`, `A = H(1/3)` and `B = 4 log 2 / √3`, the
minimum independent check count `R` on `n` physical qubits obeys

`L + log L / 2 - log 2 - log A / 2 ≤ AR ≤ L + B√(L/A) + log(L+1) + 40`.

Thus the exact leading cost per address bit is `log 2 / A`.
Every positive length is covered. The optimization includes
degenerate stabilizers. These finite and limiting statements
are new applications of binary tri-colored matchings.
-/

open F2.Tricolor Filter Real
open scoped Topology

namespace StabCode

/-- A fully specified upper bound for arbitrary lengths, obtained
by inverting the binary matching bound and padding at most seven
sites. Compare `leastRank_four_lower` for the converse. -/
theorem leastRank_four_upper (n : ℕ) :
    (leastRank n 4 : ℝ) * rate ≤ log n + penalty * √(log n / rate) +
      log (log n + 1) + 40 := by
  obtain ⟨r, hr, he⟩ := sized n
  have hh : (leastRank n 4 : ℝ) ≤ (r : ℝ) + 15 := by
    exact_mod_cast (show leastRank n 4 ≤ r + 15 by
      have := leastRank_four_matching hr (n := n) (by omega)
      omega)
  linarith [mul_le_mul_of_nonneg_right hh rate_pos.le, rate_upper]

/-- Two-sided, nonasymptotic estimate for the optimum. -/
theorem leastRank_four_band (n : ℕ) :
    log n + log (log n) / 2 - log 2 - log rate / 2 ≤ (leastRank n 4 : ℝ) * rate ∧
    (leastRank n 4 : ℝ) * rate ≤ log n + penalty * √(log n / rate) +
      log (log n + 1) + 40 := by
  exact ⟨by linarith [leastRank_four_lower n], leastRank_four_upper n⟩

private theorem ratio_upper {n : ℕ} (hn : 1 < n) :
    (leastRank n 4 : ℝ) * rate / log n ≤
      1 + (4 / rate) / √(log n / rate) + 40 / log n := by
  have hl : 0 < log n := log_pos (by exact_mod_cast hn)
  have ha := rate_pos
  have hx : 0 < √(log n / rate) := by positivity
  have he := sq_scale hl.le
  have ht : (4 / rate) / √(log n / rate) = 4 * √(log n / rate) / log n := by
    field_simp
    linarith
  rw [ht, add_assoc, ← add_div, one_add_div hl.ne',
    div_le_div_iff_of_pos_right hl]
  linarith [leastRank_four_upper n, log_scale hl.le, mul_le_mul_of_nonneg_right penalty_lt.le hx.le]

/-- Normalized leading coefficient, using natural logarithms. -/
theorem leastRank_four_normalized :
    Tendsto (fun n : ℕ => (leastRank n 4 : ℝ) * rate / log n) atTop (𝓝 1) := by
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ => √(log n / rate)) atTop atTop :=
    tendsto_sqrt_atTop.comp (hl.atTop_div_const rate_pos)
  have hh : Tendsto (fun n : ℕ => 1 + (4 / rate) / √(log n / rate) + 40 / log n)
      atTop (𝓝 1) := by
    simpa using ((hs.const_div_atTop (4 / rate)).const_add 1).add (hl.const_div_atTop 40)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [eventually_gt_atTop 1] with n hn
    exact (one_le_div (log_pos (by exact_mod_cast hn))).mpr (leastRank_four_log n)
  filter_upwards [eventually_gt_atTop 1] with n hn using ratio_upper hn

/-- **Exact asymptotic price per address bit.** The number
of independent checks divided by `log₂ n` tends to
`1 / H₂(1/3) = 1.088973…`. -/
theorem leastRank_four_limit :
    Tendsto (fun n : ℕ => (leastRank n 4 : ℝ) / (log n / log 2)) atTop
      (𝓝 (log 2 / rate)) := by
  have h := leastRank_four_normalized.mul_const (log 2 / rate)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have := rate_pos
  have : 0 < log n := log_pos (by exact_mod_cast hn)
  have : 0 < log 2 := log_pos (by norm_num)
  field_simp

end StabCode
