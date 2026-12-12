/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.ElementaryPNT2

/-!
# The least common multiple of `1, …, n`

Since `ψ(n) = log lcm(1, …, n)` (`Chebyshev.psi_eq_log_lcmUpto`), the prime number theorem
`ψ(x)/x → 1` (`ElementaryPNT.tendsto_psi_div`) says `lcm(1, …, n) = e^{n(1 + o(1))}`.

## Main results

* `ElementaryPNT.tendsto_log_lcmUpto_div`: `log lcm(1, …, n) / n → 1`.
* `ElementaryPNT.tendsto_lcmUpto_rpow`: `lcm(1, …, n)^{1/n} → e`.
* `ElementaryPNT.eventually_exp_le_lcmUpto`: eventually `lcm(1, …, n) ≥ e^{(1 - ε) n}`.
-/

open Real Filter Topology
open scoped Chebyshev

namespace ElementaryPNT

/-- `log lcm(1, …, n) / n → 1`. -/
theorem tendsto_log_lcmUpto_div :
    Tendsto (fun n : ℕ => Real.log (Nat.lcmUpto n) / n) atTop (𝓝 1) := by
  refine (tendsto_psi_div.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp [Function.comp, Chebyshev.psi_eq_log_lcmUpto]

/-- `lcm(1, …, n)^{1/n} → e`. -/
theorem tendsto_lcmUpto_rpow :
    Tendsto (fun n : ℕ => (Nat.lcmUpto n : ℝ) ^ (1 / (n : ℝ))) atTop
      (𝓝 (Real.exp 1)) := by
  refine ((Real.continuous_exp.tendsto 1).comp tendsto_log_lcmUpto_div).congr fun n => ?_
  have hpos : (0 : ℝ) < Nat.lcmUpto n := by exact_mod_cast Nat.lcmUpto_pos n
  rw [Real.rpow_def_of_pos hpos, Function.comp]
  ring_nf

/-- For every `ε > 0`, eventually `lcm(1, …, n) ≥ e^{(1 - ε) n}`. -/
theorem eventually_exp_le_lcmUpto {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.exp ((1 - ε) * n) ≤ Nat.lcmUpto n := by
  have h := (tendsto_log_lcmUpto_div.eventually (lt_mem_nhds (by linarith : 1 - ε < 1)))
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpos : (0 : ℝ) < Nat.lcmUpto n := by exact_mod_cast Nat.lcmUpto_pos n
  rw [lt_div_iff₀ hn0'] at hn
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.2 hn.le

end ElementaryPNT
