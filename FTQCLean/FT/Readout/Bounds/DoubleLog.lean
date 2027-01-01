/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.LogBudget

/-!
# Twice the rounded binary logarithm in checks

A certified comparison of the limiting constants. The integer
tests deliberately bracket the inverse without evaluating logs
numerically or rounding a root in floating point.
-/

open Filter Topology Real PauliReadout

namespace StabCode.LayerScale

set_option maxRecDepth 4096 in
private theorem bracket_lower : binEntropy (11 / 100) < log 2 / 2 := by
  have hi : (100 : ℕ) ^ 200 < 2 ^ 100 * 11 ^ 22 * 89 ^ 178 := by decide +kernel
  have hh := log_lt_log (show (0 : ℝ) < 100 ^ 200 by positivity)
    (show (100 : ℝ) ^ 200 < 2 ^ 100 * 11 ^ 22 * 89 ^ 178 by exact_mod_cast hi)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow] at hh
  push_cast at hh
  rw [binEntropy, show (1 : ℝ) - 11 / 100 = 89 / 100 by norm_num, log_inv, log_inv,
    log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num)]
  linarith

set_option maxRecDepth 4096 in
private theorem bracket_upper : log 2 / 2 < binEntropy (12 / 109) := by
  have hi : (2 : ℕ) ^ 109 * 12 ^ 24 * 97 ^ 194 < 109 ^ 218 := by decide +kernel
  have hh := log_lt_log (show (0 : ℝ) < 2 ^ 109 * 12 ^ 24 * 97 ^ 194 by positivity)
    (show (2 : ℝ) ^ 109 * 12 ^ 24 * 97 ^ 194 < 109 ^ 218 by exact_mod_cast hi)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow] at hh
  push_cast at hh
  rw [binEntropy, show (1 : ℝ) - 12 / 109 = 97 / 109 by norm_num, log_inv, log_inv,
    log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num)]
  linarith

/-- With an allowance of twice the rounded log length and full
width, the optimal number of gates per site is asymptotic to
`c log₂ n` and the optimal depth to `(1+c) log₂ n`, with the
*same* coefficient strictly between 0.33 and 0.3303. -/
theorem double_log :
    ∃ c : ℝ, 33 / 100 < c ∧ c < 3303 / 10000 ∧
      Tendsto (fun n : ℕ => (leastGates n (n - 2 * Nat.clog 2 n) n : ℝ) / (n * address n))
        atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ => (leastDepth n (n - 2 * Nat.clog 2 n) n : ℝ) / address n)
        atTop (𝓝 (1 + c)) := by
  obtain ⟨p, ⟨hp, hp', he⟩, _⟩ := fraction (by norm_num : (1 : ℝ) < 2)
  have h₁ : 11 / 100 < p := by
    by_contra! h
    have hh := binEntropy_strictMonoOn.monotoneOn ⟨hp.le, by linarith⟩
      (show 11 / 100 ∈ Set.Icc (0 : ℝ) 2⁻¹ by constructor <;> norm_num) h
    exact bracket_lower.not_ge (he.symm.le.trans hh)
  have h₂ : p < 12 / 109 := by
    by_contra! h
    have hh := binEntropy_strictMonoOn.monotoneOn
      (show 12 / 109 ∈ Set.Icc (0 : ℝ) 2⁻¹ by constructor <;> norm_num) ⟨hp.le, by linarith⟩ h
    exact bracket_upper.not_ge (hh.trans he.le)
  have hr : Tendsto (fun n : ℕ => ((2 * Nat.clog 2 n : ℕ) : ℝ) / address n) atTop (𝓝 2) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_one, id_eq] using
      (address_round (N := id) tendsto_id).const_mul 2
  refine ⟨3 * 2 * p / 2, by linarith, by linarith, ?_⟩
  exact address_limits (N := id) (R := fun n => 2 * Nat.clog 2 n) (A := id)
    tendsto_id (Eventually.of_forall fun _ => le_rfl) hr (by norm_num) hp hp' he

end StabCode.LayerScale
