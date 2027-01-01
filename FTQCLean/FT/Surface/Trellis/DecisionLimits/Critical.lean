/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Saturation
import FTQCLean.FT.Surface.Trellis.RowContrast.RateLimit
import FTQCLean.FT.Surface.Trellis.RowContrast.Majority

/-!
# Sharp leading logarithmic coefficient for physical readout noise

Use the same fresh parity experiment in both directions. Only
the seam readouts are noisy in this result. A general circuit
with additional faults still obeys the lower bound, but need
not have this same sharp leading coefficient.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed
namespace Readout

open ToggleLaw

open Filter
open scoped Topology

variable {p : ℝ} (hp : 0 < p) (hu : p < 1 / 2)
  {w : ℕ} (hw : w ≤ T + 1)

noncomputable def onlyReads := source hp (show p < 1 by linarith)

include hw in
theorem exact_risk (m k : ℕ) :
    (onlyReads hp hu).informed m T w k =
      1 - ((1 + (1 - 2 * majority p w) ^ (m + 1)) / 2) ^ k := by
  rw [onlyReads, sharp hw, success, ← overlap_majority hp.le hu.le, overlap, sub_sub_cancel]

include hw in
theorem upper (m k : ℕ) : (onlyReads hp hu).informed m T w k ≤
    (k : ℝ) / 2 * ((m + 1 : ℝ) * coefficient p ^ w) := by
  have e : p < 1 := by linarith
  rw [onlyReads, sharp hw]
  have h := (strict hp e m w).1
  refine (defect (show 0 ≤ success p m w by linarith) k).trans ?_
  have a := defect (range_contrast p (Fin w) hp e).1 (m + 1)
  have b := (limits hp.le hu.le w).2
  unfold overlap at b
  simp only [Nat.cast_add, Nat.cast_one] at a
  have r := a.trans (mul_le_mul_of_nonneg_left b (by positivity))
  unfold success
  linarith only [mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α := ℝ) k)]

variable (k : ℕ) (width horizon : ℕ → ℕ) {δ : ℝ} (hd : 0 < δ)
    (fits : ∀ᶠ m in atTop, width m ≤ horizon m + 1)

include hd fits

theorem below_exponent
    (early : ∀ᶠ m in atTop, (width m : ℝ) * (-Real.log (coefficient p)) ≤
      (1 - δ) * Real.log (m + 1 : ℝ)) :
    Tendsto (fun m => (onlyReads hp hu).informed m (horizon m) (width m) k)
      atTop (𝓝 (1 - (1 / 2) ^ k)) := by
  apply (onlyReads hp hu).general_limit k width horizon fits
  rw [onlyReads, rate]
  exact slow hp hu width hd early

theorem above_exponent
    (late : ∀ᶠ m : ℕ in atTop, (1 + δ) * Real.log (m + 1 : ℝ) ≤
      (width m : ℝ) * (-Real.log (coefficient p))) :
    Tendsto (fun m => (onlyReads hp hu).informed m (horizon m) (width m) k)
      atTop (𝓝 0) := by
  have zero := (decay hp hu width hd late).const_mul ((k : ℝ) / 2)
  rw [mul_zero] at zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds zero ?_
    (fits.mono fun m e => upper hp hu e m k)
  refine fits.mono fun m e => ?_
  rw [onlyReads, sharp e]
  obtain ⟨a, b⟩ := strict hp (show p < 1 by linarith) m (width m)
  exact sub_nonneg.mpr (pow_le_one₀ (by linarith) b.le)

end Readout
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
