/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Union
import FTQCLean.FT.Surface.Prepared.Capacity
import FTQCLean.FT.Surface.Prepared.BasisInput.Slots

/-!
# Reserving one overflow test per preparation

The controller has a port even with an empty input register, provided
the step bound is positive. So the existing pair-of-origins count
also dominates a single count of the patch assignments.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Sweep.Latency.Concurrent (supplyCost supplyCost_nonneg)
open Sweep.Latency.Concurrent.Live (q small)
open _root_.LatticeSurgery.Seam.Parallel.Register (cost)
open Relay (PortIndex Seeds)

theorem jobs_le {K r n k : ℕ} (hk : 0 < k) :
    Fintype.card (Basis.Slot K r n k) ≤ 1728 * Relay.checks K r n k := by
  let A := PortIndex K r n k
  let B := Seeds r k
  let a : A := Sum.inl (Basis.first K r n hk)
  let e : Relay.Ledger.Index K A B ↪ Relay.Ledger.Choice K A B :=
    ⟨fun i => (a, some (i, false, false), none), by
      intro i j h
      exact (Prod.mk.inj (Option.some.inj (Prod.mk.inj (Prod.mk.inj h).2).1)).1⟩
  exact (Prepared.job_count K A B).trans (Nat.mul_le_mul (by decide)
    (Fintype.card_le_of_injective _ e.injective |>.trans (Nat.le_add_left _ _)))

theorem slots_le {K r n k : ℕ} (hk : 0 < k) :
    Fintype.card (Basis.Slot K r n k) * cost q (K + 2) ≤ Prepared.budget K r n k := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (jobs_le (K := K) (r := r) (n := n) hk)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  have hq : 0 ≤ q := by unfold q; positivity
  rw [Prepared.budget, Relay.budget, ← mul_assoc]
  exact mul_le_mul h (le_add_of_nonneg_right (supplyCost_nonneg K r hq small))
    (Relay.Tree.cost_nonneg _) (by positivity)

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
