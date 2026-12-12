/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.SquarefreeLog
import FTQCLean.ForMathlib.FiniteField.TotientRatio
import FTQCLean.ForMathlib.FiniteField.DedekindPsi

/-!
# Logarithmic means: `∑ 1/φ(n)`, `∑ σ(n)/n²`, `∑ ψ(n)/n²`, `∑ φ(n)/n²`

If the mean of `f` is `c`, then `∑_{n ≤ N} f(n)/n ~ c log N`
(`SquarefreeLog.tendsto_A_div_log`). Applied to the mean values proved elsewhere:

* `LogarithmicMeans.tendsto_sum_inv_totient_div_log`: **Landau's theorem**
  `∑_{n ≤ N} 1/φ(n) ~ (ζ(2) ζ(3)/ζ(6)) log N`;
* `LogarithmicMeans.tendsto_sum_sigma_div_sq_div_log`: `∑ σ(n)/n² ~ (π²/6) log N`;
* `LogarithmicMeans.tendsto_sum_psi_div_sq_div_log`: `∑ ψ(n)/n² ~ (15/π²) log N`;
* `LogarithmicMeans.tendsto_sum_totient_div_sq_div_log`: `∑ φ(n)/n² ~ (6/π²) log N`.
-/

open Finset Filter Topology
open scoped ArithmeticFunction.sigma

namespace LogarithmicMeans

/-- Mean value to logarithmic mean: if `(1/N) ∑_{n ≤ N} f(n) → c` then
`(∑_{n ≤ N} f(n)/n) / log N → c`. -/
theorem tendsto_sum_div_log {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, f n) / N) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, f n / n) / Real.log N) atTop (𝓝 c) :=
  SquarefreeLog.tendsto_A_div_log f h

/-- **Landau**: `∑_{n ≤ N} 1/φ(n) ~ (ζ(2) ζ(3)/ζ(6)) log N`, with the constant given by
`∑ μ(d)²/(d φ(d))` (`WintnerMean.tsum_G_mul_zeta_six`). -/
theorem tendsto_sum_inv_totient_div_log :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, 1 / (Nat.totient n : ℝ)) / Real.log N) atTop
      (𝓝 (∑' d, WintnerMean.g d / d)) := by
  refine (tendsto_sum_div_log WintnerMean.tendsto_mean_div_totient).congr fun N => ?_
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.1 hn).1.ne'
  field_simp

/-- `∑_{n ≤ N} σ(n)/n² ~ (π²/6) log N`. -/
theorem tendsto_sum_sigma_div_sq_div_log :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, (σ 1 n : ℝ) / (n : ℝ) ^ 2) / Real.log N) atTop
      (𝓝 (Real.pi ^ 2 / 6)) := by
  refine (tendsto_sum_div_log WintnerMean.tendsto_mean_sigma_div).congr fun N => ?_
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [div_div, sq]

/-- `∑_{n ≤ N} ψ(n)/n² ~ (15/π²) log N` for Dedekind's `ψ`. -/
theorem tendsto_sum_psi_div_sq_div_log :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, (DedekindPsi.psi n : ℝ) / (n : ℝ) ^ 2) /
      Real.log N) atTop (𝓝 (15 / Real.pi ^ 2)) := by
  refine (tendsto_sum_div_log DedekindPsi.tendsto_mean_psi_div).congr fun N => ?_
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [div_div, sq]

lemma tendsto_mean_totient_div :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, (Nat.totient n : ℝ) / n) / N) atTop
      (𝓝 (6 / Real.pi ^ 2)) := by
  have hb : Tendsto (fun N : ℕ => (2 + Real.log N) / N) atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have := h1.add h2
    rw [add_zero] at this
    refine this.congr fun N => ?_
    simp [add_div]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := TotientRatio.abs_sum_totient_div_sub_le N hN
  rw [Real.norm_eq_abs]
  have e : (∑ n ∈ Ioc 0 N, (Nat.totient n : ℝ) / n) / N - 6 / Real.pi ^ 2 =
      (∑ n ∈ Ioc 0 N, (Nat.totient n : ℝ) / n - 6 * N / Real.pi ^ 2) / N := by
    field_simp
  rw [e, abs_div, abs_of_pos hN0]
  exact div_le_div_of_nonneg_right h hN0.le

/-- `∑_{n ≤ N} φ(n)/n² ~ (6/π²) log N`. -/
theorem tendsto_sum_totient_div_sq_div_log :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, (Nat.totient n : ℝ) / (n : ℝ) ^ 2) / Real.log N)
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  refine (tendsto_sum_div_log tendsto_mean_totient_div).congr fun N => ?_
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [div_div, sq]

end LogarithmicMeans
