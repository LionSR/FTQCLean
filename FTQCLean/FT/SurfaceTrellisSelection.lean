/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfacePreparedCapacity

/-!
# Arbitrarily large distances in the physical threshold construction

Every positive-length program pays at least one strictly positive
logical failure allowance. Finitely many small distances therefore
have a positive common lower bound on the budget, independent of
factory depth. Tightening the target excludes all of them.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

namespace Comparison

open SurfaceDelivery
open Sweep.Latency.Concurrent (supplyCost supplyCost_nonneg)
open Sweep.Latency.Concurrent.Live (q small)

theorem cost_pos (K : ℕ) : 0 < cost q (K + 2) := by
  have hq : 0 < q := by unfold q; positivity
  have hs := (below (by norm_num) hq.le small).1
  have h : 2 * Real.exp 1 * ((10 : ℕ) : ℝ) * Real.sqrt (effectiveRate q) < 1 := by
    exact_mod_cast rate_lt_one hq.le hs
  have hp : 0 < effectiveRate q := by unfold effectiveRate; positivity
  unfold cost uniformBound clusterBound
  exact div_pos (by positivity) (sub_pos.mpr h)

theorem floor_cost (K r n : ℕ) {k : ℕ} (hk : 0 < k) :
    cost q (K + 2) ≤ budget K r n k := by
  have pos := cost_pos K
  have s := supplyCost_nonneg K r (by unfold q; positivity) small
  have hc : 1 ≤ Relay.checks K r n k := by unfold Relay.checks; omega
  have hc' : (1 : ℝ) ≤ Relay.checks K r n k := by exact_mod_cast hc
  unfold budget Relay.budget
  have hv := mul_le_mul_of_nonneg_right hc' (add_nonneg pos.le s)
  linarith

theorem above (n : ℕ) {k : ℕ} (D : ℕ) (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) (hu : ε ≤ 1) :
    ∃ K r, D ≤ K ∧ budget K r n k ≤ ε := by
  obtain ⟨δ, pos, tiny⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ K < D, δ < cost q (K + 2) := by
    induction D with
    | zero => exact ⟨1, one_pos, fun K h => (Nat.not_lt_zero K h).elim⟩
    | succ D ih =>
      obtain ⟨a, ha, hyp⟩ := ih
      refine ⟨min a (cost q (D + 2) / 2), lt_min ha (half_pos (cost_pos D)), ?_⟩
      intro K h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with l|rfl
      · exact lt_of_le_of_lt (min_le_left ..) (hyp K l)
      exact lt_of_le_of_lt (min_le_right ..) (half_lt_self (cost_pos K))
  obtain ⟨_, _, pick⟩ := parameters
  obtain ⟨K, r, _, _, pay⟩ := pick n k (min δ ε) (lt_min pos hε) ((min_le_right ..).trans hu)
  refine ⟨K, r, ?_, pay.trans (min_le_right ..)⟩
  exact le_of_not_gt fun h => (tiny K h).not_ge
    ((floor_cost K r n hk).trans (pay.trans (min_le_left ..)))

end Comparison


end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
