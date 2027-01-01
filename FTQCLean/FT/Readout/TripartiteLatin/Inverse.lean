/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.Faster
import FTQCLean.FT.Readout.TripartiteLatin.Resources
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Crossing

/-!
# How many resources does a gate budget buy?

At premium `e(k) = (23/3)√k + g(k)` with `k^(1/4) ≪ g ≪ √k`
in the little-oh sense, the maximum saving in layers, controls
or spare sites is asymptotic to `(3/14)g²/√k`. Below the threshold
one circuit saves all three resources. Above it a relaxed
circuit cannot save even one of them by that amount.
-/

open Filter Real Topology StabCode.Work Symp.Checks.TripartiteLatin
open Symp.Checks.TripartiteLatin.IntermediateBudget

namespace PauliReadout

variable {e : ℕ → ℕ} {a : ℝ} (h : IntermediateBudget e)
include h

theorem trial_window (ha : 0 < a) :
    ∀ᶠ k in atTop, ∃ p, FastWindow k (trial e a k) p :=
  (h.room ha).mono fun _ hk => ⟨_, freeExcess_faster hk⟩

/-- At any smaller constant the same circuit saves all three resources. -/
theorem trial_fits (ha : 0 < a) (hu : a < 3 / 14) :
    ∀ᶠ k in atTop,
      let s := 3 * k.sqrt - trial e a k
      Direct (k + s) k s (k + s + 2 * k + e k) s := by
  filter_upwards [h.room ha, h.affordable ha hu (trial_window h ha)] with k hk he
  let s := 3 * k.sqrt - trial e a k
  exact (Direct.faster hk (A := s) le_rfl (by omega)).mono le_rfl le_rfl
    (Nat.add_le_add_left he.le _) le_rfl

theorem eventually_feasible : ∀ᶠ k in atTop, premium k ≤ e k :=
  (trial_fits h (a := 1 / 7) (by norm_num) (by norm_num)).mono fun _ hd =>
    (iff_spare.mp hd.work_bound).1

/-- At any larger constant a saving on even one budget is impossible. -/
theorem trial_excluded (ha : 3 / 14 < a) :
    ∀ᶠ k in atTop, ∀ {n A T}, Relaxed n k A (n + 2 * k + e k) T →
      3 * k.sqrt - trial e a k < min T (min A (n - k)) := by
  have hp : 0 < a := by linarith
  filter_upwards [h.room hp, h.excluded ha (trial_window h hp)] with k hk he
  intro n A T hd
  by_contra! hx
  have := hd.faster_lower hk hx
  exact he.not_ge (FastWindow.floorPrice_le.mpr (by omega))

variable {R : ℕ → ℕ → ℕ → ℕ} {w : ℕ} (r : ResourceCost R w)
include r

/-- Inverse law for a resource objective with uniform rate `w`.
The optimum ranges over all register lengths and schedules. -/
theorem resourceAtPremium_inverse (hw : 0 < w) :
    Tendsto (fun k => (3 * (w : ℝ) * k.sqrt - resourceAtPremium k (e k) R) /
      savingsScale k (e k)) atTop (𝓝 (3 * (w : ℝ) / 14)) := by
  apply h.cost_limit (f := fun k => resourceAtPremium k (e k) R) hw
  · intro a ha hu
    exact (trial_fits h ha hu).mono fun _ hd => r.upper hd
  intro a ha
  filter_upwards [trial_excluded h ha, eventually_feasible h] with k hd he
  exact r.floor he (fun hx => (hd hx).le)

end PauliReadout
