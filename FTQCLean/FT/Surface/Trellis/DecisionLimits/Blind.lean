/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Distance
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Deadline
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Suffix

/-!
# The fixed-deadline seam obstruction with growing distance

At every fixed positive physical rate up to 1/2 and every fixed
deadline, the worst of the two logical inputs gives total variation
at least 1/2 minus any tolerance once the seam is long enough.
The estimate holds before and after the destructive terminal.

The repeated experiment uses a fresh unknown logical input and an
independent circuit draw at each step. The controller can use the
entire classical past and its own randomization.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

open ToggleLaw

variable {w k : ℕ} {p : ℝ}

theorem single_bound (hp : 0 < p) (hu : p ≤ 1 / 2) (hw : w ≤ T + 1) (D : Decision m T w) :
    ∃ b, 1 - success p m w ≤ statDist (bitLaw D p b) (expected m b) :=
  one_of hp hu D (indistinct hp hu hw D)

theorem repeated_bound (hp : 0 < p) (hu : p ≤ 1 / 2) (hw : w ≤ T + 1)
    (S : Strategy m T w k) :
    ∃ b, 1 - success p m w ^ k ≤ statDist (repeated p S b) (ideal m b) :=
  many_of hp hu (le_trans (by norm_num) (strict hp (by linarith) m w).1)
    (indistinct hp hu hw) S

theorem fixed_deadline (hp : 0 < p) (hu : p ≤ 1 / 2) (w : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ m₀, ∀ m ≥ m₀, ∀ T, w ≤ T + 1 → ∀ D : Decision m T w,
      ∃ b, 1 / 2 - η < statDist (bitLaw D p b) (expected m b) := by
  obtain ⟨a, b⟩ := range_contrast p (Fin w) hp (by linarith)
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one a b
  obtain ⟨m₀, hm⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds hη))
  refine ⟨m₀, fun m le T hw D => ?_⟩
  obtain ⟨c, hc⟩ := single_bound hp hu hw D
  refine ⟨c, lt_of_lt_of_le ?_ hc⟩
  unfold success
  linarith only [hη, hm (m + 1) (by omega)]

theorem completed_window (hp : 0 < p) (hu : p ≤ 1 / 2) (b : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ m₀, ∀ m ≥ m₀, ∀ T, b ≤ T → ∃ a, ∀ d,
      1 / 2 - η < statDist (finished (deterministic (commits m T b)) p d a)
        (expected m a) := by
  obtain ⟨m₀, h⟩ := fixed_deadline hp hu (b + 1) hη
  refine ⟨m₀, fun m le T hb => ?_⟩
  obtain ⟨a, ha⟩ := h m le T (Nat.succ_le_succ hb) (deterministic (commits m T b))
  exact ⟨a, fun d => by rw [marginal]; exact ha⟩

end LatticeSurgery.Seam.Parallel.Merged.Deadline
