/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.RefundMean
import FTQCLean.FT.Readout.TotalGates.WholePower
import FTQCLean.ForMathlib.Analysis.PowerMean

/-!
# Polynomial gate savings in individual and cumulative budgets

For `g = c k^α` strictly between the fourth and cube roots, the
local step has size `(7/3c) k^(1/2-α)`. Across all payloads below
`N` the total removable gate count is asymptotic to
`7 N^(3/2-α) / (6 c (3/2-α))`. So is the sum of the costs of the
next unit. Each optimization is over the full set of lengths.
-/

open Filter Real Topology StabCode.Work StabCode.Work.CubicSurplus StabCode.Work.Whole

namespace PauliReadout.Whole

open Cubic
open CeilingGrid Critical

namespace Charge

open Finset UniformMean

variable {α c : ℝ} (hl : 1 / 4 < α) (hu : α < 1 / 3) (hc : 0 < c)
  (b : Charge) {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ} (r : ResourceCost R w) (hw : 0 < w)

private theorem scale_pow {k : ℕ} (hk : 0 < k) (d : ℝ) :
    d * (c * (k : ℝ) ^ α) / √(k : ℝ) = d / (k : ℝ) ^ (1 / 2 - α) * c := by
  rw [Real.rpow_sub (by positivity : (0 : ℝ) < k), Real.sqrt_eq_rpow]
  field_simp

private theorem transfer {P Q : ℕ → Prop} {x : ℝ}
    (ht : Tendsto (fraction P) atTop (𝓝 x)) (he : ∀ k, 0 < k → (P k ↔ Q k)) :
    Tendsto (fraction Q) atTop (𝓝 x) := by
  classical
  have hj : ∀ᶠ k in atTop, P k ↔ Q k := (eventually_gt_atTop 0).mono he
  exact tendsto_order.mpr ⟨fun _ hl => SquareFrequency.eventual_lower
    (hj.mono fun _ e => e.mp) ht hl, fun _ hu => SquareFrequency.eventual_upper
      (hj.mono fun _ e => e.mpr) ht hu⟩

include hu hc in
private theorem cumulative {d : ℕ → ℕ}
    (hd : Tendsto (avg (fun k => d k * (c * (k : ℝ) ^ α) / √(k : ℝ))) atTop (𝓝 (7 / 6))) :
    Tendsto (fun n => (∑ k ∈ range n, (d k : ℝ)) / (n : ℝ) ^ (3 / 2 - α))
      atTop (𝓝 (7 / (6 * c * (3 / 2 - α)))) := by
  have hh := PowerMean.transfer (β := 1 / 2 - α) (by linarith) hd
    (v := fun k => (d k : ℝ) * c) (by
      intro k hk
      rw [scale_pow hk]
      field_simp)
  rw [show 1 / 2 - α + 1 = 3 / 2 - α by ring] at hh
  have ht := hh.div_const c
  rw [div_div, div_div, show 6 * ((3 / 2 - α) * c) = 6 * c * (3 / 2 - α) by ring] at ht
  apply ht.congr
  intro n
  rw [← sum_mul, div_right_comm, mul_div_cancel_right₀ _ hc.ne']

include hl hu hc r hw

theorem power_step :
    let g := fun k : ℕ => c * (k : ℝ) ^ α
    Tendsto (fun k => ((b.refund g R k : ℝ) + b.upgrade g R w k) / (k : ℝ) ^ (1 / 2 - α))
      atTop (𝓝 (7 / (3 * c))) := by
  have hh := (b.split_limit (power_surplus hl (by linarith) hc) r hw (power_zero hu)).div_const c
  rw [show 7 / (3 * c) = 7 / 3 / c by ring]
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [scale_pow hk, mul_div_cancel_right₀ _ hc.ne']

theorem power_frequency (x : ℝ) :
    let g := fun k : ℕ => c * (k : ℝ) ^ α
    Tendsto (fraction (fun k => x * (k : ℝ) ^ (1 / 2 - α) ≤ b.refund g R k))
      atTop (𝓝 (clip (1 - 3 * c / 7 * x))) ∧
    Tendsto (fraction (fun k => (b.upgrade g R w k : ℝ) ≤ x * (k : ℝ) ^ (1 / 2 - α)))
      atTop (𝓝 (clip (3 * c / 7 * x))) := by
  intro g
  have hp := b.uniform (power_surplus hl (by linarith) hc) r hw (slow_power hl (by linarith))
    (power_zero hu) (3 * c / 7 * x)
  have he (d : ℕ → ℕ) (k : ℕ) (hk : 0 < k) :
      scaled g d k = 3 * c / 7 * ((d k : ℝ) / (k : ℝ) ^ (1 / 2 - α)) := by
    unfold scaled StabCode.Work.Whole.slope g
    rw [show 3 * c / 7 * ((d k : ℝ) / (k : ℝ) ^ (1 / 2 - α)) =
      3 / 7 * ((d k : ℝ) / (k : ℝ) ^ (1 / 2 - α) * c) by ring, ← scale_pow hk]
    ring
  refine ⟨transfer hp.1 ?_, transfer hp.2 ?_⟩
  · intro k hk
    rw [he _ _ hk, mul_le_mul_iff_right₀ (by positivity), le_div_iff₀ (by positivity)]
  intro k hk
  rw [he _ _ hk, mul_le_mul_iff_right₀ (by positivity), div_le_iff₀ (by positivity)]

theorem power_sum :
    let g := fun k : ℕ => c * (k : ℝ) ^ α
    let a := 7 / (6 * c * (3 / 2 - α))
    Tendsto (fun n => (∑ k ∈ range n, (b.refund g R k : ℝ)) / (n : ℝ) ^ (3 / 2 - α))
      atTop (𝓝 a) ∧
    Tendsto (fun n => (∑ k ∈ range n, (b.upgrade g R w k : ℝ)) / (n : ℝ) ^ (3 / 2 - α))
      atTop (𝓝 a) := by
  have hp := b.mean_limits (power_surplus hl (by linarith) hc) r hw
    (slow_power hl (by linarith)) (power_zero hu)
  exact ⟨cumulative hu hc hp.1, cumulative hu hc hp.2⟩

end Charge

end PauliReadout.Whole
