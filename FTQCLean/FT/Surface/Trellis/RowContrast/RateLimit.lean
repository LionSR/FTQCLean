/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.RowContrast.Slow

/-!
# The upper side of the one-row exponent

Above log d divided by minus the log of the binary channel
coefficient, distance times the row overlap goes to zero.
The conclusion is specific to the isolated readout model when
used to deduce an upper bound on logical error.
-/

open Finset

namespace SurfaceComputation.ToggleLaw

variable {p : ℝ} {w : ℕ}

open Filter
open scoped Topology

theorem defect {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 - x ^ n ≤ n * (1 - x) := by
  have h := one_add_mul_le_pow (show -2 ≤ x - 1 by linarith) n
  rw [show 1 + (x - 1) = x by ring] at h
  linarith only [h]

theorem decay (hp : 0 < p) (hu : p < 1 / 2) (width : ℕ → ℕ) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ᶠ m : ℕ in atTop, (1 + δ) * Real.log (m + 1 : ℝ) ≤
      (width m : ℝ) * (-Real.log (coefficient p))) :
    Tendsto (fun m : ℕ => (m + 1 : ℝ) * coefficient p ^ width m) atTop (𝓝 0) := by
  have pos := (coefficient_range hp hu).1
  have grow : Tendsto (fun m : ℕ => Real.log (m + 1 : ℝ)) atTop atTop := by
    have g : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact Real.tendsto_log_atTop.comp (by simpa using g)
  have zero := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (grow.const_mul_atTop hd))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds zero
    (Eventually.of_forall fun _ => by positivity) ?_
  refine h.mono fun m e => ?_
  change _ ≤ Real.exp (-(δ * Real.log (m + 1 : ℝ)))
  rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  linarith only [e]

end SurfaceComputation.ToggleLaw
