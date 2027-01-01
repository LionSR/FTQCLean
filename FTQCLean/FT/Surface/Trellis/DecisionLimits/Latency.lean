/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Minimax
import FTQCLean.FT.Surface.Trellis.RowContrast.Necessary

/-!
# Logarithmic necessary lookahead for a newly measured seam

If all input words have error at most ε, every early-commit
policy must satisfy the inequality below. At fixed p this forces
the deadline in rounds to grow at least logarithmically in
k (m+1) / ε. The tighter version keeps the log(w+1) term.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

open ToggleLaw

variable {w k : ℕ} {p ε : ℝ}

theorem required (hp : 0 < p) (hu : p ≤ 1 / 2) (hw : w ≤ T + 1) (hk : 1 ≤ k)
    (he : ε ≤ 1 / 4) (S : Strategy m T w k)
    (h : ∀ b, statDist (repeated p S b) (ideal m b) ≤ ε) :
    (k : ℝ) * (m + 1) * p * coefficient p ^ w ≤ 8 * ε * (w + 1 : ℝ) := by
  obtain ⟨b, hb⟩ := repeated_bound hp hu hw S
  simpa only [Nat.cast_add, Nat.cast_one] using needed hp hu hk he (hb.trans (h b))

theorem required_log (hp : 0 < p) (hu : p < 1 / 2) (hw : w ≤ T + 1) (hk : 1 ≤ k)
    (pos : 0 < ε) (he : ε ≤ 1 / 4) (S : Strategy m T w k)
    (h : ∀ b, statDist (repeated p S b) (ideal m b) ≤ ε) :
    Real.log (k * (m + 1 : ℝ) * p / (8 * ε)) ≤
      w * (-Real.log (coefficient p)) + Real.log (w + 1) := by
  have a := required hp hu.le hw hk he S h
  have hc := (coefficient_range hp hu).1
  have kt : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have t := Real.log_le_log (by positivity) a
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (show 8 * ε ≠ 0 by positivity) (by positivity)] at t
  rw [Real.log_div (by positivity) (by positivity)]
  linarith only [t]

theorem logarithmic (hp : 0 < p) (hu : p < 1 / 2) (hw : w ≤ T + 1) (hk : 1 ≤ k)
    (pos : 0 < ε) (he : ε ≤ 1 / 4) (S : Strategy m T w k)
    (h : ∀ b, statDist (repeated p S b) (ideal m b) ≤ ε) :
    Real.log (k * (m + 1 : ℝ) * p / (8 * ε)) / Real.log (2 / coefficient p) ≤ w := by
  obtain ⟨a, b⟩ := coefficient_range hp hu
  have c : 1 < 2 / coefficient p := (one_lt_div a).mpr (by linarith)
  have z : (w + 1 : ℝ) ≤ 2 ^ w := by exact_mod_cast (show w + 1 ≤ 2 ^ w from Nat.lt_two_pow_self)
  have t := Real.log_le_log (by positivity) z
  rw [Real.log_pow] at t
  rw [div_le_iff₀ (Real.log_pos c), Real.log_div (by norm_num) a.ne']
  linarith only [t, required_log hp hu hw hk pos he S h]

end LatticeSurgery.Seam.Parallel.Merged.Deadline
