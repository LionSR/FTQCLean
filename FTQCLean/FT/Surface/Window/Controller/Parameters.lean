/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Budget

/-!
# Choosing distance and factory level

Spend half the error allowance on large clusters in the sliding
preparations. The remaining half covers the comparison compiler.
The requested size bounds only change by a uniform constant.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

theorem parameters :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (Sweep.steps n k)
      let t := 1 + Real.log (N / ε)
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ L * t ∧ (3 : ℝ) ^ r ≤ L * t ∧ budget K r n k ≤ ε := by
  obtain ⟨L, hL, h⟩ := Prepared.parameters
  have ha : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨L * (1 + Real.log 2), one_le_mul_of_one_le_of_one_le hL (by linarith), ?_⟩
  intro n k ε hε he N t
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from le_max_left ..)
  have hn : (1 : ℝ) ≤ N / ε := (one_le_div hε).mpr (he.trans hN)
  obtain ⟨K, r, hd, hr, cap⟩ := h n k (ε / 2) (by positivity) (by linarith)
  have e : L * (1 + Real.log (N / (ε / 2))) ≤ L * (1 + Real.log 2) * t := by
    rw [show (N : ℝ) / (ε / 2) = N / ε * 2 by ring,
      Real.log_mul (by linarith) (by norm_num), mul_assoc L (1 + _)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    unfold t
    linarith [mul_nonneg ha (Real.log_nonneg hn)]
  exact ⟨K, r, hd.trans e, hr.trans e, by unfold budget; linarith⟩

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
