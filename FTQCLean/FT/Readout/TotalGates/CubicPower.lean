/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.CubicBounds
import FTQCLean.FT.Readout.TotalGates.Power
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.PowerBudget

/-!
# Polynomial separation at the same nominal surcharge

For `1/3 < α < 1/2` both resource savings have leading
exponent `2α - 1/2`. Their difference has exponent `3α - 1`.
-/

open Filter Asymptotics Real Topology StabCode.Work StabCode.Work.CubicSurplus
open Symp.Checks.TripartiteLatin

namespace PauliReadout.Cubic

variable {α c : ℝ} (hl : 1 / 3 < α) (hu : α < 1 / 2) (hc : 0 < c)
  {R S : ℕ → ℕ → ℕ → ℕ} {w u : ℕ} (r : ResourceCost R w) (hw : 0 < w)
  (s : ResourceCost S u) (hv : 0 < u)

/-- The second scale for polynomial allowances, away from zero. -/
theorem power_unit :
    ∀ᶠ k : ℕ in atTop, second (fun k : ℕ => c * (k : ℝ) ^ α) k =
      c ^ 3 * (k : ℝ) ^ (3 * α - 1) := by
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [second, mul_pow, ← Real.rpow_mul_natCast (by positivity), Real.rpow_sub (by positivity),
    Real.rpow_one, ← mul_div_assoc]
  push_cast
  rw [mul_comm α]

include hl hu hc

theorem power : CubicSurplus (fun k : ℕ => c * (k : ℝ) ^ α) := by
  refine ⟨?_, (power_surplus (by linarith) hu hc).below⟩
  have he : Tendsto (fun k : ℕ => (k : ℝ) ^ (3 * α - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 3 * α - 1)).comp tendsto_natCast_atTop_atTop
  exact (he.const_mul_atTop (pow_pos hc 3)).congr' (power_unit.mono fun _ he => he.symm)

include r hw s hv

theorem power_bounds :
    Band (fun k => ((resourceAtPremium k (powerBudget α c k) R : ℝ) / w -
      (resourceAtGates k (powerGates α c k) S : ℝ) / u) / (c ^ 3 * (k : ℝ) ^ (3 * α - 1)))
      (27 / 686) (99 / 686) := by
  have hh := difference (power hl hu hc) r hw s hv
  constructor
  · intro b hb
    filter_upwards [hh.1 b hb, power_unit (α := α) (c := c)] with k hk he
    rw [← he]
    exact hk
  intro b hb
  filter_upwards [hh.2 b hb, power_unit (α := α) (c := c)] with k hk he
  rw [← he]
  exact hk

theorem power_theta :
    (fun k => (resourceAtPremium k (powerBudget α c k) R : ℝ) / w -
      (resourceAtGates k (powerGates α c k) S : ℝ) / u)
      =Θ[atTop] (fun k : ℕ => (k : ℝ) ^ (3 * α - 1)) := by
  apply (difference_theta (power hl hu hc) r hw s hv).trans
  have he : second (fun k : ℕ => c * (k : ℝ) ^ α) =ᶠ[atTop]
      fun k => c ^ 3 * (k : ℝ) ^ (3 * α - 1) := power_unit
  exact he.isTheta.trans (IsTheta.const_mul_left (pow_pos hc 3).ne' (isTheta_refl _ _))

end PauliReadout.Cubic
