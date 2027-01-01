/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Attempt.Hold
import FTQCLean.FT.Surface.Prepared.Attempt.Candidate

/-!
# Releasing a waiting child for the next distillation attempt

The delay is strictly positive. Its zero companion is prepared at
the first wait of this particular child. Each other child has its
own distinct reservation. There is no child certification oracle.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Relay (Packet)
open Bell (Single Allowed EndDraw)
open Initialization (Block Square)
variable {R : Type} {m : ℕ} {D : R → EndDraw m}

open Scanned (SameProcess)
open Bell (packMask)
open Relay.Storage (Carried)
open Memory.Extraction (DeviceDraw)

namespace Storage

variable {k : ℕ} {s : Fin k → Line m} {d : Fin k → Relay.Row m}
    {p : Packet m} {u : Square m}

theorem preserved (ok : ∀ j, Valid D (s j) (d j)) (hu : Supplied D u .zero) (hp : p.Good D)
    (r : (batch s).Tape) (live : (batch s).run (initial u p).ket r ≠ 0) :
    Packet.Good D (pack ((batch s).run (initial u p).ket r)) := by
  simp only [batch, Process.thenDo] at r live ⊢
  obtain ⟨a, b, _, hb, c, h⟩ := carry ok (initial_carried hu hp) r.1
  refine pack_good live hb (c := c * (pa a *ᵥ Target.ket m .zero) r.2) ?_
  rw [Process.run_bind, h, Process.run_smul, mul_smul]
  exact congrArg (c • ·)
    (Relay.take_tensor (packMask a b) (Target.ket m .zero) (Target.ket m .t) r.2)

theorem ready (pos : 0 < k) (ok : ∀ j, Valid D (s j) (d j)) (hu : Supplied D u .zero)
    {P : Prop} (hp : P → Packet.Good D p) :
    (release s u p).Ensures (Packet.Ready D P) := by
  refine Process.ensures_draw _ _ _ _ _ fun r live => ?_
  by_cases e : P
  · obtain ⟨q, hq, perfect⟩ := preserved ok hu (hp e) r live
    exact ⟨q, hq, fun _ => perfect trivial⟩
  · obtain ⟨a, ha, φ, hφ, h⟩ := arbitrary pos ok (initial u p).ket r
    rw [pack_eq live]
    exact Packet.ready live ha hφ h (fun x => (e x).elim)

def beginAt (u : QRM15Point) : Fin (Hold.delay u) :=
  ⟨0, lt_of_lt_of_le (by decide) (Hold.delay_bounds u).1⟩

def companion (s : Panel m) (u : QRM15Point) : Square m :=
  (s (Hold.address u (beginAt u))).extra (.inr (.inr false))

noncomputable def prepare (s : Panel m) (C : QRM15Point → Draw (Packet m))
    (u : QRM15Point) : Draw (Packet m) :=
  (C u).bind (release (fun i => s (Hold.address u i)) (companion s u))

theorem prepare_ready {s : Panel m} {d : Relay.Panel m} (ok : ∀ j, Valid D (s j) (d j))
    {C : QRM15Point → Draw (Packet m)} {P : Prop} (u : QRM15Point)
    (child : P → (C u).Ensures (Packet.Good D)) :
    (prepare s C u).Ensures (Packet.Ready D P) := by
  have h : (C u).Ensures (fun q => P → Packet.Good D q) := fun t ht x => child x t ht
  exact h.bind (fun _ e => ready (beginAt u).isLt (fun i => ok (Hold.address u i))
    ((ok (Hold.address u (beginAt u))).extra (.inr (.inr false))) e)

end Storage

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
