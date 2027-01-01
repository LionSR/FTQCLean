/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.BandDecoder.ShortAttains

/-!
# An explicit distance, repetition and deadline tradeoff

For a fixed small physical rate and fixed nontrivial accuracy,
the number of reports must be at least logarithmic in distance
and a logarithmic number suffices. The constants in the two
estimates differ. Both concern the same unknown parity task.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed
namespace Source

open ToggleLaw

variable {A : Type} [Fintype A] (M : Source A)

variable {k w : ℕ} {ε : ℝ} (hw : w ≤ T + 1)

include hw in
theorem lower_log (hu : M.rate < 1 / 2) (hk : 1 ≤ k) (pos : 0 < ε) (he : ε ≤ 1 / 4)
    (h : M.informed m T w k ≤ ε) :
    Real.log (k * (m + 1 : ℝ) * M.rate / (8 * ε)) ≤
      w * (-Real.log (coefficient M.rate)) + Real.log (w + 1) := by
  have hp := M.rate_pos
  have u := (M.bounds hw m k).1.trans h
  have a : (k : ℝ) * (m + 1) * M.rate * coefficient M.rate ^ w ≤ 8 * ε * (w + 1 : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using needed hp hu.le hk he u
  have hc := (coefficient_range hp hu).1
  have kt : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have t := Real.log_le_log (by positivity) a
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (show 8 * ε ≠ 0 by positivity) (by positivity)] at t
  rw [Real.log_div (by positivity) (by positivity)]
  linarith only [t]

include hw in
theorem sufficient (hp : M.p ≤ Short.rate) (pos : 0 < w) (hm : w ≤ m + 1) (k : ℕ) :
    M.informed m T w k ≤ 24 * k * (m + 1 : ℝ) ^ 3 / 2 ^ w := by
  have e := (M.upper (m := m) (show w - 1 ≤ T by omega) hp k).trans
    (mul_le_mul_of_nonneg_left (Short.cost_bound (show w - 1 ≤ m by omega))
      (Nat.cast_nonneg (α := ℝ) k))
  rw [Nat.sub_add_cancel pos] at e
  exact e.trans_eq (by ring)

include hw in
theorem upper_log (hp : M.p ≤ Short.rate) (hw0 : 0 < w) (hm : w ≤ m + 1)
    (hk : 1 ≤ k) (pos : 0 < ε)
    (h : Real.log (24 * k * (m + 1 : ℝ) ^ 3 / ε) ≤ w * Real.log 2) :
    M.informed m T w k ≤ ε := by
  have kt : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [← Real.log_pow] at h
  have a := (Real.log_le_log_iff (by positivity) (by positivity)).mp h
  refine (M.sufficient hw hp hw0 hm k).trans ?_
  rw [div_le_iff₀ (by positivity), mul_comm ε]
  exact (div_le_iff₀ pos).mp a

end Source
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
