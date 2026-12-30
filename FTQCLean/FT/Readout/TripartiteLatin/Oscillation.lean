/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TripartiteLatin.Limits
import FTQCLean.FT.Readout.PeakCap
import FTQCLean.Stabilizer.TripartiteLatin.Oscillation

/-!
# Three layers change the lower envelope

The coefficient at a deadline of `3⌊√k⌋+1` has lower limit
`√56/3`, twice the one at `3⌊√k⌋+4`. It does not converge.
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
  have p := Design.tight hk
  have h := Direct.of_tripartite p (A := 3 * k.sqrt + 1) le_rfl (by omega)
  have hg : tight k ∈ {c | ∃ n A, Direct n k A (n + 2 * k + c) (3 * k.sqrt + 1)} :=
    ⟨_, _, h⟩
  obtain ⟨_, _, hu⟩ : ∃ n A, Direct n k A
      (n + 2 * k + freeExcess k (3 * k.sqrt + 1)) (3 * k.sqrt + 1) := Nat.sInf_mem ⟨_, hg⟩
  have := hu.relaxed.cap_lower (w := 1) hk (by decide) (min_le_left _ _)
  exact ⟨by omega, Nat.sInf_le hg⟩

/-- Fixing just one of the three resources to its tight budget
already forces the position-dependent correction. -/
theorem deadlineGates_window (hk : 65536 ≤ k.sqrt) (ha : n - k ≤ A)
    (ht : min T (min A (n - k)) = 3 * k.sqrt + 1) :
    Window k (deadlineGates n k A T - (n + 2 * k)) := by
  obtain ⟨hl, hg, hu, hd⟩ := tripartite_prices (Design.tight hk) (by omega) ha
    (show 3 * k.sqrt + 1 ≤ T by omega)
  have := hd.relaxed.cap_lower hk (by decide : 1 ≤ 1) ht.le
  constructor <;> omega

open TripartiteLatin

/-- Sharp lower envelope and a two-sided estimate at the
opposite end of the range. -/
theorem freeExcess_oscillation :
    let f := fun k => freeExcess k (3 * k.sqrt + 1)
    liminf (scaled f) atTop = √56 / 3 ∧
      √182 / 3 ≤ limsup (scaled f) atTop ∧ limsup (scaled f) atTop ≤ 37 * √30 / 45 := by
  intro f
  have hw : ∀ᶠ k in atTop, Window k (f k) := eventually_large.mono fun _ => freeExcess_window
  exact ⟨Window.lower_envelope hw, Window.upper_envelope_ge hw,
    tight_limsup (admits_free (Eventually.of_forall fun _ => le_rfl))⟩

theorem freeExcess_no_limit (a : ℝ) :
    ¬Tendsto (scaled fun k => freeExcess k (3 * k.sqrt + 1)) atTop (𝓝 a) :=
  Window.no_limit (eventually_large.mono fun _ => freeExcess_window) a

theorem deadlineGates_oscillation {n A T : ℕ → ℕ}
    (h : ∀ᶠ k in atTop, n k - k ≤ A k ∧
      min (T k) (min (A k) (n k - k)) = 3 * k.sqrt + 1) :
    let f := fun k => deadlineGates (n k) k (A k) (T k) - (n k + 2 * k)
    liminf (scaled f) atTop = √56 / 3 ∧
      √182 / 3 ≤ limsup (scaled f) atTop ∧ limsup (scaled f) atTop ≤ 37 * √30 / 45 := by
  intro f
  have hw : ∀ᶠ k in atTop, Window k (f k) := by
    filter_upwards [h, eventually_large] with k ⟨ha, ht⟩ hk
    exact deadlineGates_window hk ha ht
  refine ⟨Window.lower_envelope hw, Window.upper_envelope_ge hw, tight_limsup ?_⟩
  apply admits_deadline
  filter_upwards [h] with k ⟨ha, ht⟩
  omega

end PauliReadout
