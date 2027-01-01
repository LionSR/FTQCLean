/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.BasisInput.Batch

/-!
# Executing a classical input on the protected register clock

All data and work preparations end together at the input boundary.
For each preparation record the same root factories and waiting
recoveries run on demand. The law sums those records with their
actual weights.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Basis

open Relay (Packet PortIndex RowIndex Roots Seeds RegisterKet)
open Route (origins history comparison)
open Sweep.Latency (compile steps compile_correct)
open Sweep.Latency.Concurrent (group)
open Initialization (Block Square)

variable {K r n k : ℕ}
variable {Ω : Type} (path : Ω → Finset (Location K r n k))
    (L : FaultLabels Ω K r n k) (x : Logical.Bits n)

variable (hn : 0 < n) (hk : 0 < k) {Y : Type} [DecidableEq Y] (P : Logical.Circuit n Y k)

theorem sample_eq (ω : Ω) (y : Y) :
    evaluate path L x hn hk P ω y =
      (sample path L x ω).expect fun v => fixed path L hn P ω v (input hk v) y := by
  unfold evaluate batch Draw.expect fixed
  simp only [Draw.bind, Draw.map, Function.comp_apply, Finset.mul_sum,
    mul_assoc, run, Draw.expect]
  exact Fintype.sum_sigma _

structure Scheduled (ω : Ω) : Prop where
  branch : ∀ v, Clock.Executes hn K (Timing.ticks K r) k (driver path L ω v) (root path L ω v)
    (P.compile Sweep.Latency.selectSite) 0 (fixed path L hn P ω v)
  law : ∀ y, evaluate path L x hn hk P ω y =
    (sample path L x ω).expect fun v => fixed path L hn P ω v (input hk v) y

theorem scheduled (ω : Ω) : Scheduled path L x hn hk P ω :=
  ⟨scheduled_fixed path L hn P ω, sample_eq path L x hn hk P ω⟩

theorem bounded_support (n k d : ℕ) (hn : 0 < n) (hk : 0 < k) :
    ∃ K r, ∀ {Ω Y : Type} [DecidableEq Y] (P : Logical.Circuit n Y k)
      (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k) (ω : Ω),
      #(path ω) ≤ d → ∀ x, Scheduled path L x hn hk P ω ∧
        evaluate path L x hn hk P ω = P.law (Logical.ket x) := by
  obtain ⟨K, r, ok⟩ := choose_clear n k d
  refine ⟨K, r, ?_⟩
  intro Ω Y _ P path L ω limit x
  exact ⟨scheduled path L x hn hk P ω, evaluate_eq path L x hn hk P (ok path L ω limit)⟩

end Basis

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
