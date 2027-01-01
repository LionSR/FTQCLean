/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.Faster
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.FastSpectrum

/-!
# The cost of saving layers, controls and sites

The correction is measured relative to `(23/3)√k`. For a growing
sublinear saving `m` from `3⌊√k⌋`, its ratio to `√m k^(1/4)` tends
to `√42/3`. For constant `m` the normalized prices have a whole
interval of limit points. Both statements hold even when the
competitor can change the length and width with every payload.
-/

open Filter Real Topology StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

variable {m n A T : ℕ → ℕ}

theorem freeExcess_fast_window (hm : Tendsto (fun k => (m k : ℝ) / k.sqrt) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, FastWindow k (m k) (freeExcess k (3 * k.sqrt - m k)) :=
  (FastWindow.eventually_room hm).mono fun _ => freeExcess_faster

theorem deadlineGates_fast_window (hm : Tendsto (fun k => (m k : ℝ) / k.sqrt) atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, n k - k ≤ A k ∧ min (T k) (min (A k) (n k - k)) = 3 * k.sqrt - m k) :
    ∀ᶠ k in atTop, FastWindow k (m k) (deadlineGates (n k) k (A k) (T k) - (n k + 2 * k)) := by
  filter_upwards [FastWindow.eventually_room hm, h] with k hk ⟨ha, ht⟩
  exact deadlineGates_faster hk ha ht

/-- Leading term across all physical lengths. -/
theorem freeExcess_growing (hm : Tendsto (fun k => (m k : ℝ) / k.sqrt) atTop (𝓝 0))
    (hg : Tendsto m atTop atTop) :
    Tendsto (fun k => correction k (freeExcess k (3 * k.sqrt - m k)) /
      (√(m k : ℝ) * √√(k : ℝ))) atTop (𝓝 (√42 / 3)) :=
  FastWindow.growing (freeExcess_fast_window hm) hm hg

/-- Same limit at given lengths when any one of the three caps binds. -/
theorem deadlineGates_growing (hm : Tendsto (fun k => (m k : ℝ) / k.sqrt) atTop (𝓝 0))
    (hg : Tendsto m atTop atTop)
    (h : ∀ᶠ k in atTop, n k - k ≤ A k ∧ min (T k) (min (A k) (n k - k)) = 3 * k.sqrt - m k) :
    Tendsto (fun k => correction k (deadlineGates (n k) k (A k) (T k) - (n k + 2 * k)) /
      (√(m k : ℝ) * √√(k : ℝ))) atTop (𝓝 (√42 / 3)) :=
  FastWindow.growing (deadlineGates_fast_window hm h) hm hg

theorem freeExcess_spectrum (m : ℕ) (x : ℝ) :
    MapClusterPt x atTop (scaled fun k => freeExcess k (3 * k.sqrt - m)) ↔
      √(98 + 42 * (m : ℝ)) / 3 ≤ x ∧ x ≤ √(224 + 42 * (m : ℝ)) / 3 :=
  FastWindow.spectrum (freeExcess_fast_window (m := fun _ => m)
    ((tendsto_natCast_atTop_atTop.comp FastWindow.root_tends).const_div_atTop _)) x

theorem deadlineGates_spectrum (m : ℕ)
    (h : ∀ᶠ k in atTop, n k - k ≤ A k ∧ min (T k) (min (A k) (n k - k)) = 3 * k.sqrt - m)
    (x : ℝ) :
    MapClusterPt x atTop (scaled fun k => deadlineGates (n k) k (A k) (T k) - (n k + 2 * k)) ↔
      √(98 + 42 * (m : ℝ)) / 3 ≤ x ∧ x ≤ √(224 + 42 * (m : ℝ)) / 3 :=
  FastWindow.spectrum (deadlineGates_fast_window (m := fun _ => m)
    ((tendsto_natCast_atTop_atTop.comp FastWindow.root_tends).const_div_atTop _) h) x

end PauliReadout
