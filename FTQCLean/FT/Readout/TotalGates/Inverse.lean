/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Cost
import FTQCLean.FT.Readout.TripartiteLatin.Inverse
import FTQCLean.Stabilizer.CheckCost.TotalGates.Shortening

/-!
# Resource savings at fixed total cost

The trial at any coefficient below `3/14` uses a short register,
so it fits the absolute budget. Above `3/14` the lower price
still rules out any saving of that size, including for a
competitor that exchanges spare sites for premium.
-/

open Filter Real Topology StabCode.Work Symp.Checks.TripartiteLatin
open Symp.Checks.TripartiteLatin.IntermediateBudget

namespace PauliReadout

variable {e : ℕ → ℕ} {a : ℝ} (h : IntermediateBudget e)
include h

theorem total_trial_fits (ha : 0 < a) (hu : a < 3 / 14) :
    ∀ᶠ k in atTop, let s := 3 * k.sqrt - trial e a k
      Direct (k + s) k s (fixedGates k (e k)) s := by
  filter_upwards [trial_fits h ha hu] with k hd
  exact hd.mono le_rfl le_rfl (by unfold fixedGates; omega) le_rfl

theorem total_feasible : ∀ᶠ k in atTop, totalWork k ≤ fixedGates k (e k) :=
  (total_trial_fits h (a := 1 / 7) (by norm_num) (by norm_num)).mono fun _ hd =>
    hd.work_bound.totalWork_le

/-- Uniform exclusion over all lengths at one absolute gate count. -/
theorem total_trial_excluded (ha : 3 / 14 < a) :
    ∀ᶠ k in atTop, ∀ {n A T}, Relaxed n k A (fixedGates k (e k)) T →
      3 * k.sqrt - trial e a k < min T (min A (n - k)) := by
  have hp : 0 < a := by linarith
  have hx := h.excluded_with ha (trial_window h hp) h.shortening_small
  filter_upwards [h.room hp, hx, h.effective_price] with k hk he hg
  intro n A T hd
  by_contra! hu
  have := hd.faster_lower hk hu
  have := hg hd.total_work
  exact he.not_ge (FastWindow.floorPrice_le.mpr (by omega))

/-- Optimal resource saving, measured relative to `3√k` per
unit weight. The gate budget does not depend on register size. -/
theorem resourceAtGates_limit {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ} (r : ResourceCost R w) (hw : 0 < w) :
    Tendsto (fun k : ℕ => (3 * (w : ℝ) * √(k : ℝ) - resourceAtGates k (fixedGates k (e k)) R) /
      savingsScale k (e k)) atTop (𝓝 (3 * (w : ℝ) / 14)) := by
  apply h.remove_floor (f := fun k => resourceAtGates k (fixedGates k (e k)) R)
  apply h.cost_limit hw
  · intro a ha hu
    exact (total_trial_fits h ha hu).mono fun _ hd => r.total_upper hd
  intro a ha
  filter_upwards [total_trial_excluded h ha, total_feasible h] with k hd he
  exact r.total_floor he (fun hx => (hd hx).le)

end PauliReadout
