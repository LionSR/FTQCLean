/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.PrimeNumberTheorem

/-!
# The primorial, and primes in `(N, (1 + ε) N]`

Consequences of the prime number theorem (`ElementaryPNT.tendsto_theta_div`,
`ElementaryPNT.tendsto_primeCounting_mul_log_div`).

## Main results

* `ElementaryPNT.tendsto_log_primorial_div`: `log(n#) / n → 1`.
* `ElementaryPNT.tendsto_primorial_rpow`: `(n#)^{1/n} → e`.
* `ElementaryPNT.tendsto_floor_mul_div`: `⌊cN⌋ / N → c`.
* `ElementaryPNT.tendsto_primeCounting_interval`: `(π((1 + ε)N) - π(N)) log N / N → ε`.
-/

open Real Filter Topology
open scoped Chebyshev

namespace ElementaryPNT

/-- `log (p_1 ⋯ p_k) / n → 1` for the primorial `n# = ∏_{p ≤ n} p`. -/
theorem tendsto_log_primorial_div :
    Tendsto (fun n : ℕ => Real.log (primorial n) / n) atTop (𝓝 1) := by
  refine (tendsto_theta_div.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp [Function.comp, Chebyshev.theta_eq_log_primorial]

/-- `(n#)^{1/n} → e`. -/
theorem tendsto_primorial_rpow :
    Tendsto (fun n : ℕ => (primorial n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (Real.exp 1)) := by
  refine ((Real.continuous_exp.tendsto 1).comp tendsto_log_primorial_div).congr fun n => ?_
  have hpos : (0 : ℝ) < primorial n := by exact_mod_cast primorial_pos n
  rw [Real.rpow_def_of_pos hpos, Function.comp]
  ring_nf

lemma tendsto_floor_mul_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ => (⌊c * N⌋₊ : ℝ) / N) atTop (𝓝 c) := by
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun N : ℕ => c - (N : ℝ)⁻¹) atTop (𝓝 c) := by
    simpa using (tendsto_inv_atTop_zero.comp hn).const_sub c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have h := Nat.lt_floor_add_one (c * N)
    rw [le_div_iff₀ hN0]
    have : (c - (N : ℝ)⁻¹) * N = c * N - 1 := by field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hN0]
    exact Nat.floor_le (by positivity)

/-- **Primes in `(N, (1 + ε) N]`**: `(π((1 + ε)N) - π(N)) log N / N → ε`. -/
theorem tendsto_primeCounting_interval {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ => ((Nat.primeCounting ⌊(1 + ε) * N⌋₊ : ℝ) - Nat.primeCounting N) *
      Real.log N / N) atTop (𝓝 ε) := by
  have hc : (0 : ℝ) < 1 + ε := by linarith
  set F : ℕ → ℕ := fun N => ⌊(1 + ε) * N⌋₊ with hF
  have hFtop : Tendsto F atTop atTop := by
    refine tendsto_atTop_mono (fun N => ?_) tendsto_id
    rw [hF, id]
    exact Nat.le_floor (by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hpnt := tendsto_primeCounting_mul_log_div
  have h1 := hpnt.comp hFtop
  have h2 := tendsto_floor_mul_div hc
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- `log F / log N → 1`
  have h3 : Tendsto (fun N : ℕ => Real.log N / Real.log (F N)) atTop (𝓝 1) := by
    have hl : Tendsto (fun N : ℕ => Real.log ((F N : ℝ) / N)) atTop (𝓝 (Real.log (1 + ε))) :=
      ((Real.continuousAt_log hc.ne').tendsto).comp h2
    have hinv : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp hn)
    have h4 := ((hl.mul hinv).const_add 1).inv₀ (by norm_num)
    rw [mul_zero, add_zero, inv_one] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with N hN
    have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hlN : 0 < Real.log N := Real.log_pos hN1
    have hFN : (N : ℝ) ≤ F N := by
      rw [hF]
      exact_mod_cast Nat.le_floor (by nlinarith)
    have hF0 : (0 : ℝ) < F N := by linarith
    rw [Real.log_div hF0.ne' hN0.ne']
    field_simp
    ring
  have h := ((h1.mul h2).mul h3).sub hpnt
  rw [one_mul, mul_one, add_sub_cancel_left] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hFN : (N : ℝ) ≤ F N := by
    rw [hF]
    exact_mod_cast Nat.le_floor (by nlinarith)
  have hF1 : (1 : ℝ) < F N := by linarith
  have hlF : 0 < Real.log (F N) := Real.log_pos hF1
  simp only [Function.comp]
  field_simp
  ring

end ElementaryPNT
