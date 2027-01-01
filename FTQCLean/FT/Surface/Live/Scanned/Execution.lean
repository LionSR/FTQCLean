/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Schedule

/-!
# The on-demand execution of the native compiled circuit

All register and factory actions run directly on their reserved
circuit marks. The execution certificate is pathwise and does not
require any good event.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Relay (RowIndex Roots Packet)
open Relay.Clock (Future lookup lookup_at replay)
open Bell (packet)
open Sweep.Latency (steps selectSite)
open Sweep.Latency.Concurrent (group)
open Clock (Executes)

variable {Ω : Type} {K r n k : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

/-- A value for indices outside the reservation. -/
def unused (m : ℕ) : Line m :=
  ⟨fun _ _ => 0, 0, packet (fun _ _ => 0), fun _ _ => 0⟩

noncomputable def atRow (ω : Ω) (i : ℕ) :=
  if hi : i < steps n (Timing.ticks K r) k then row path L ω ⟨i, hi⟩ else unused (K + 1)

noncomputable def driver (ω : Ω) : Relay.Clock.Bank n (K + 1) where
  use i p := actual (atRow path L ω i) p
  free := by
    intro i p a h
    cases a with
    | gate | merge => rfl
    | read _ dst =>
      cases dst with
      | t => exact (h rfl).elim
      | _ => rfl

theorem rows_eq (ω : Ω) (R : Roots K k) :
    (fun (i : RowIndex K r n k) (_ : Fin 1) =>
      (driver path L ω).use (0 + i.val) (lookup n (Timing.ticks K r) R (0 + i.val))) =
        program path L ω R := by
  funext i j
  rw [Nat.zero_add, lookup_at R i]
  have h : atRow path L ω i.val = row path L ω i := dite_eq_left i.isLt
  exact congrArg (fun u => actual u (R (group i))) h

variable {Y : Type} [DecidableEq Y] (hn : 0 < n) (P : Logical.Circuit n Y k)

theorem replay_eq (ω : Ω) :
    replay (driver path L ω) (root path L ω) hn (Timing.ticks K r)
        (lookup n (Timing.ticks K r)) (P.compile selectSite) 0 =
      evaluate path L hn P ω := by
  funext ψ y
  unfold replay evaluate roots
  apply congrArg (Register.Factory.Draw.expect _)
  funext R
  exact congrArg (fun f => (Sweep.Latency.compile hn (Timing.ticks K r) P).eval f ψ y)
    (rows_eq path L ω R)

theorem scheduled (ω : Ω) :
    Executes hn K (Timing.ticks K r) k (driver path L ω) (root path L ω)
      (P.compile selectSite) 0 (evaluate path L hn P ω) := by
  let W := Timing.ticks K r
  obtain ⟨V, cert, run⟩ := Clock.replay_exec (driver path L ω) (root path L ω) hn
    (o := 0) (P.compile selectSite) (by rw [Nat.zero_add]; exact le_rfl) (Clock.ready path L ω)
  have fresh : Future n W k 0 (m := K + 1) (lookup n W) := fun R i _ => lookup_at R i
  refine cert.congr ?_
  rw [← replay_eq]
  exact (funext fun ψ => funext fun y => run _ fresh ψ y).symm

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
