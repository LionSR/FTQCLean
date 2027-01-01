/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.BandDecoder.Vanishing
import FTQCLean.FT.Surface.Trellis.RowContrast.Slow
import FTQCLean.FT.Surface.Trellis.RowContrast.Majority
import FTQCLean.FT.Surface.Trellis.MergeRecord.StampRates
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Committed

/-!
# Logarithmic order for an irrevocable physical ZZ decision

Use the same type-dependent circuit noise and the same full
measurement record in both directions. Uniformly in the unused
suffix, a sufficiently early deadline leads to the guessing law.
The constructive logarithmic deadline gives vanishing risk.
The constants do not assert a sharp critical coefficient.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed
namespace Circuit

open Filter ToggleLaw
open scoped Topology

variable {p : ℝ} (hp : 0 < p) (hu : p < 1 / 2)

noncomputable def experiment := noise hp (show p < 1 by linarith)

theorem finite_bound {w : ℕ} (hw : w ≤ T + 1) (m k : ℕ) :
    1 - ((1 + (1 - 2 * majority p w) ^ (m + 1)) / 2) ^ k ≤
      (experiment hp hu).informed m T w k := by
  have h := ((experiment hp hu).bounds hw m k).1
  rw [experiment, effective, success] at h
  rw [← overlap_majority hp.le hu.le, overlap, sub_sub_cancel]
  exact h

theorem shortfall (k : ℕ) (width horizon : ℕ → ℕ) {δ : ℝ} (hd : 0 < δ)
    (fits : ∀ᶠ m in atTop, width m ≤ horizon m + 1)
    (fast : ∀ᶠ m in atTop, (width m : ℝ) * (-Real.log (coefficient p)) ≤
      (1 - δ) * Real.log (m + 1 : ℝ)) :
    Tendsto (fun m => (experiment hp hu).informed m (horizon m) (width m) k)
      atTop (𝓝 (1 - (1 / 2) ^ k)) := by
  apply (experiment hp hu).general_limit k width horizon fits
  rw [experiment, effective]
  exact slow hp hu width hd fast

theorem separation (small : p ≤ Short.rate) (w k : ℕ) :
    Tendsto (fun m => (experiment hp hu).informed m m w k)
      atTop (𝓝 (1 - (1 / 2) ^ k)) ∧
    Tendsto (fun m => (experiment hp hu).informed m m (Short.width m) k) atTop (𝓝 0) := by
  have a : ∀ᶠ m in atTop, w ≤ m + 1 := (eventually_ge_atTop w).mono fun _ h => by omega
  exact ⟨(experiment hp hu).minimax_limit w k id a, (experiment hp hu).logarithmic_limit small k⟩

end Circuit
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
