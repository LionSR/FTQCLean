/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Inverse
import FTQCLean.Stabilizer.CheckCost.TotalGates.Surplus

/-!
# Optimal savings per extra gate above the minimum total

Let `g` be the extra gates over the true minimum or over
`3k + (32/3)√k`. For either convention, rounding and errors
of smaller order leave the saving `(3w/14 + o(1))g²/√k`
unchanged. Here `w` is the resource cost per unit when all
three resource counts are equal.
-/

open Filter Real Topology StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

variable {g : ℕ → ℝ} {G : ℕ → ℕ} (h : GateSurplus g)
  {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ} (r : ResourceCost R w) (hw : 0 < w)

include h

theorem gates_feasible
    (hp : Tendsto (fun k : ℕ => ((G k : ℝ) - (3 * k + 32 / 3 * √(k : ℝ))) / g k)
      atTop (𝓝 1)) :
    ∀ᶠ k in atTop, totalWork k ≤ G k := by
  filter_upwards [total_feasible (h.intermediate hp), h.fixed_eq hp] with k hk he
  exact hk.trans_eq he

include r hw

theorem resourceAtGates_inverse
    (hp : Tendsto (fun k : ℕ => ((G k : ℝ) - (3 * k + 32 / 3 * √(k : ℝ))) / g k)
      atTop (𝓝 1)) :
    Tendsto (fun k : ℕ => (3 * (w : ℝ) * √(k : ℝ) - resourceAtGates k (G k) R) /
      (g k ^ 2 / √(k : ℝ))) atTop (𝓝 (3 * (w : ℝ) / 14)) := by
  have he := h.intermediate hp
  have hh := (resourceAtGates_limit he r hw).mul (h.units hp)
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards [h.fixed_eq hp, he.scale_tends.eventually (eventually_gt_atTop 0)] with k hx ht
  rw [← mul_div_assoc, div_mul_cancel₀ _ ht.ne', hx]

/-- A surcharge relative to the exact minimum, including
an arbitrary lower-order perturbation. -/
theorem resourceAtGates_surplus
    (hp : Tendsto (fun k => ((G k : ℝ) - totalWork k) / g k) atTop (𝓝 1)) :
    Tendsto (fun k : ℕ => (3 * (w : ℝ) * √(k : ℝ) - resourceAtGates k (G k) R) /
      (g k ^ 2 / √(k : ℝ))) atTop (𝓝 (3 * (w : ℝ) / 14)) :=
  resourceAtGates_inverse h r hw (h.price_iff.mpr hp)

omit h in
/-- Give the optimizer exactly `b k` gates above the minimum. -/
theorem extra_gates {b : ℕ → ℕ} (hb : GateSurplus (fun k => b k)) :
    Tendsto (fun k : ℕ =>
      (3 * (w : ℝ) * √(k : ℝ) - resourceAtGates k (totalWork k + b k) R) /
      ((b k : ℝ) ^ 2 / √(k : ℝ))) atTop (𝓝 (3 * (w : ℝ) / 14)) := by
  apply resourceAtGates_surplus (G := fun k => totalWork k + b k) hb r hw
  apply tendsto_const_nhds.congr'
  filter_upwards [hb.unbounded.eventually (eventually_gt_atTop 0)] with k hk
  rw [Nat.cast_add, add_sub_cancel_left, div_self hk.ne']

end PauliReadout
