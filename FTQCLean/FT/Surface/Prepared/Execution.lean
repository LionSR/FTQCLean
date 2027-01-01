/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Schedule

/-!
# Scheduled execution and averaging on the physical input

For a fixed physical path the full preparation experiment is
sampled independently of the logical input. Each resulting execution
has its own actual prepared work input, factory kernels and register
driver. Empty slots outside the reservation are unreachable.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Relay (RowIndex Roots Packet)
open Relay.Clock (Future lookup lookup_at replay)
open Initialization (Block)
open Sweep.Latency (steps selectSite)
open Sweep.Latency.Concurrent (group)
open Clock (Executes)

variable {Ω : Type} {K r n k : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

/-- A value for indices outside the reservation. -/
noncomputable def unused (m : ℕ) : Line m :=
  ⟨fun _ _ => 0, 0, ⟨Bell.packet (fun _ _ => 0), Block.pack 0, Block.pack 0⟩,
    fun _ _ => 0, fun _ => Block.pack 0⟩

noncomputable def atRow (ω : Ω) (v : Stock K r n k) (i : ℕ) :=
  if hi : i < steps n (Timing.ticks K r) k then row path L ω v ⟨i, hi⟩ else unused (K + 1)

noncomputable def driver (ω : Ω) (v : Stock K r n k) : Relay.Clock.Bank n (K + 1) where
  use i p := actual (atRow path L ω v i) p
  free := by
    intro i p a h
    cases a with
    | gate | merge => rfl
    | read _ dst =>
      cases dst with
      | t => exact (h rfl).elim
      | _ => rfl

theorem rows_eq (ω : Ω) (v : Stock K r n k) (R : Roots K k) :
    (fun (i : RowIndex K r n k) (_ : Fin 1) =>
      (driver path L ω v).use (0 + i.val) (lookup n (Timing.ticks K r) R (0 + i.val))) =
        program path L ω v R := by
  funext i j
  rw [Nat.zero_add, lookup_at R i]
  have h : atRow path L ω v i.val = row path L ω v i := dite_eq_left i.isLt
  exact congrArg (fun u => actual u (R (group i))) h

variable {Y : Type} [DecidableEq Y] (hn : 0 < n) (P : Logical.Circuit n Y k)

theorem replay_eq (ω : Ω) (v : Stock K r n k) :
    replay (driver path L ω v) (root path L ω v) hn (Timing.ticks K r)
        (lookup n (Timing.ticks K r)) (P.compile selectSite) 0 =
      fixed path L hn P ω v := by
  funext ψ y
  unfold replay fixed roots
  apply congrArg (Register.Factory.Draw.expect _)
  funext R
  exact congrArg (fun f => (Sweep.Latency.compile hn (Timing.ticks K r) P).eval f ψ y)
    (rows_eq path L ω v R)

theorem scheduled_fixed (ω : Ω) (v : Stock K r n k) :
    Executes hn K (Timing.ticks K r) k (driver path L ω v) (root path L ω v)
      (P.compile selectSite) 0 (fixed path L hn P ω v) := by
  let W := Timing.ticks K r
  obtain ⟨V, cert, run⟩ := Clock.replay_exec (driver path L ω v) (root path L ω v) hn
    (o := 0) (P.compile selectSite) (by rw [Nat.zero_add]; exact le_rfl) (Clock.ready path L ω v)
  have fresh : Future n W k 0 (m := K + 1) (lookup n W) := fun R i _ => lookup_at R i
  refine cert.congr ?_
  rw [← replay_eq]
  exact (funext fun ψ => funext fun y => run _ fresh ψ y).symm

/-- Every preparation record has an on-demand execution. The actual
law is its Born-weighted average on the physical work input. -/
structure Scheduled (ω : Ω) : Prop where
  branch : ∀ v, Executes hn K (Timing.ticks K r) k (driver path L ω v) (root path L ω v)
    (P.compile selectSite) 0 (fixed path L hn P ω v)
  law : ∀ ψ y, evaluate path L hn P ω ψ y =
    (Route.sample path L ω).expect fun v => fixed path L hn P ω v (input path L ω v ψ) y

theorem scheduled (ω : Ω) : Scheduled path L hn P ω :=
  ⟨scheduled_fixed path L hn P ω, sample_eq path L hn P ω⟩

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
