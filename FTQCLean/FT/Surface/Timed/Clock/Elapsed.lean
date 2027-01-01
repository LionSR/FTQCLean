/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Clock.Duration

/-!
# Elementary depth bound

The start-up allowance covers the longest preparation circuit.
Factory launches are staggered independently of the input.
The dependence on the source budget is linear in the number of
instructions times the logarithmic scale.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

variable {K r n k : ℕ}

theorem depth_bound {T : ℝ} (hd : ((K + 2 : ℕ) : ℝ) ≤ T)
    (hr : (3 : ℝ) ^ r ≤ T) (k : ℕ) :
    (depth K r k : ℝ) ≤ 27617 * T ^ 2 + 192 * k * T := by
  have two : 2 ≤ T := by push_cast at hd; linarith
  have pos : 0 ≤ T := by linarith
  have reg : (span (K + 1) : ℝ) ≤ 24 * T := by
    unfold span scan
    push_cast at hd ⊢
    linarith
  have prep : (startupTime K : ℝ) ≤ 65 * T ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hd 2
    unfold startupTime
    push_cast at h ⊢
    nlinarith
  have step := Sweep.Latency.Concurrent.ticks_le hd hr
  have ticks : (Timing.ticks K r : ℝ) ≤ 1148 * T := by push_cast at step; linarith
  have factory : (duration K r : ℝ) ≤ 1148 * T * (24 * T) :=
    (show (duration K r : ℝ) ≤ (Timing.ticks K r : ℝ) * span (K + 1) by
      exact_mod_cast duration_bound K r).trans
        (mul_le_mul ticks reg (by positivity) (by positivity))
  have space := mul_le_mul_of_nonneg_left reg (show (0 : ℝ) ≤ 8 * k by positivity)
  unfold depth boundary start
  push_cast
  linarith

/-- A positive duration keeps different controller appointments disjoint. -/
theorem ordered {i j : ℕ} (h : i < j) :
    boundary K r i + span (K + 1) ≤ boundary K r j := by
  rw [← contiguous, boundary, boundary]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem disjoint {i j z : ℕ}
    (hi : boundary K r i ≤ z) (ei : z < boundary K r i + span (K + 1))
    (hj : boundary K r j ≤ z) (ej : z < boundary K r j + span (K + 1)) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (ei.not_ge ((ordered h).trans hj)).elim
  · exact h
  exact (ej.not_ge ((ordered h).trans hi)).elim

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
