/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.Limits
import FTQCLean.FT.Readout.TripartiteLatin.Saving
import FTQCLean.FT.Readout.Bounds.PeakPrice
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Oscillation

/-!
# Three layers change the lower envelope

The coefficient at a deadline of `3⌊√k⌋+1` has lower limit
`√56/3`, twice the one at `3⌊√k⌋+4`. Its upper limit is `√182/3`.
These statements allow optimization of both the code length
and the control count separately at each payload.
-/

open Filter Real Topology StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

variable {k n A T : ℕ}

/-- A cap on depth alone suffices, with arbitrary length
and controls. -/
theorem freeExcess_window (hk : 65536 ≤ k.sqrt) :
    Window k (freeExcess k (3 * k.sqrt + 1)) := by
  obtain ⟨he, _, _, hu⟩ := (Direct.tight hk (A := 3 * k.sqrt + 1) le_rfl (by omega)).free_price
  have hp := hu.relaxed.peak_price (ρ := 0) hk (min_le_left _ _)
  rw [show peakDemand k 0 = capDemand k 1 by simp [peakDemand, capDemand]] at hp
  refine ⟨by omega, he, fun ht hq => ?_⟩
  exact (Direct.next_width ht hq (A := 3 * k.sqrt + 1) le_rfl (by omega)).free_price.1

/-- Fixing just one of the three resources to its tight budget
already forces the position-dependent correction. -/
theorem deadlineGates_window (hk : 65536 ≤ k.sqrt) (ha : n - k ≤ A)
    (ht : min T (min A (n - k)) = 3 * k.sqrt + 1) :
    Window k (deadlineGates n k A T - (n + 2 * k)) := by
  obtain ⟨hl, hg, hu, hd⟩ := tripartite_prices (Design.tight hk) (by omega) ha
    (show 3 * k.sqrt + 1 ≤ T by omega)
  have hp := hd.relaxed.peak_price (ρ := 0) hk ht.le
  rw [show peakDemand k 0 = capDemand k 1 by simp [peakDemand, capDemand]] at hp
  refine ⟨by omega, by omega, fun h₁ h₂ => ?_⟩
  have p := (Direct.next_width h₁ h₂ (by omega : k + (3 * k.sqrt + 1) ≤ n) ha).mono
    le_rfl le_rfl le_rfl (by omega : 3 * k.sqrt + 1 ≤ T)
  have := (deadlineGates_spec p).2
  omega

/-- Both envelopes for a tight deadline, optimizing over all
lengths and control counts. -/
theorem freeExcess_oscillation :
    let f := fun k => freeExcess k (3 * k.sqrt + 1)
    liminf (scaled f) atTop = √56 / 3 ∧
      limsup (scaled f) atTop = √182 / 3 := by
  intro f
  have hw : ∀ᶠ k in atTop, Window k (f k) := eventually_large.mono fun _ => freeExcess_window
  exact ⟨Window.lower_envelope hw, Window.upper_envelope hw⟩

theorem freeExcess_no_limit (a : ℝ) :
    ¬Tendsto (scaled fun k => freeExcess k (3 * k.sqrt + 1)) atTop (𝓝 a) :=
  Window.no_limit (eventually_large.mono fun _ => freeExcess_window) a

theorem deadlineGates_oscillation {n A T : ℕ → ℕ}
    (h : ∀ᶠ k in atTop, n k - k ≤ A k ∧
      min (T k) (min (A k) (n k - k)) = 3 * k.sqrt + 1) :
    let f := fun k => deadlineGates (n k) k (A k) (T k) - (n k + 2 * k)
    liminf (scaled f) atTop = √56 / 3 ∧
      limsup (scaled f) atTop = √182 / 3 := by
  intro f
  have hw : ∀ᶠ k in atTop, Window k (f k) := by
    filter_upwards [h, eventually_large] with k ⟨ha, ht⟩ hk
    exact deadlineGates_window hk ha ht
  exact ⟨Window.lower_envelope hw, Window.upper_envelope hw⟩

end PauliReadout
