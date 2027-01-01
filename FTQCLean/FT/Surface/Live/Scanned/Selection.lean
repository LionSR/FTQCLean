/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Hold

/-!
# Acceptance and retry on the native circuits

The four bits are computed from actual records. The raw weights
retain every rejected branch. Three rejections still select the
fixed fallback on exactly those records.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Relay (Packet Supplies)
open SurfaceDelivery

variable {m : ℕ}

noncomputable def raw (s : Panel m) (p : Supplies m) : Batch (SurfReg 6 m) m :=
  (round s p).bind (takeTarget m)

noncomputable def candidate (s : Panel m) (p : Supplies m) : Draw (Option (Packet m)) :=
  (raw s p).draw (encode m prep) (initial_mass m) fun r =>
    if (raw s p).value r then some (Packet.pack ((raw s p).run (encode m prep) r)) else none

theorem candidate_weight (s : Panel m) (p : Supplies m) (r : (candidate s p).Tape) :
    (candidate s p).weight r = mass ((raw s p).run (encode m prep) r) := rfl

theorem candidate_flag (s : Panel m) (p : Supplies m) (r : (candidate s p).Tape) :
    (candidate s p).value r = none ↔ (round s p).value r.1 ≠ 0 := by
  change (if decide ((round s p).value r.1 = 0) then some _ else none) = none ↔ _
  split <;> simp_all

noncomputable def attempt (s : Panel m) (C : QRM15Point → Draw (Packet m)) :
    Draw (Option (Packet m)) :=
  (Draw.all (Storage.prepare s C)).bind (candidate s)

noncomputable def retry (s : Retry → Panel m) (C : Retry → QRM15Point → Draw (Packet m)) :
    Draw (Packet m) := (Draw.all fun c => attempt (s c) (C c)).map Relay.first

inductive SameResult : Option (Packet m) → Option (Packet m) → Prop
  | reject : SameResult none none
  | accept {p q : Packet m} (h : SamePacket p q) : SameResult (some p) (some q)

theorem SameResult.select {v w : Option (Packet m)} (h : SameResult v w)
    {p q : Packet m} (g : SamePacket p q) : SamePacket (v.getD p) (w.getD q) := by
  cases h with
  | reject => exact g
  | accept h => exact h

theorem first_same {s t : Retry → Option (Packet m)} (h : ∀ c, SameResult (s c) (t c)) :
    SamePacket (Relay.first s) (Relay.first t) :=
  (h 0).select ((h 1).select ((h 2).select (SamePacket.refl _)))

theorem raw_same {s : Panel m} {t : Relay.Panel m} (ok : ∀ j, Matches (s j) (t j))
    {p q : Supplies m} (hp : ∀ u, SamePacket (p u) (q u)) :
    SameProcess (raw s p) (Relay.raw t q) :=
  (round_same ok hp).bind fun _ => SameProcess.refl _

theorem select_same {X : Type} [Fintype X] [DecidableEq X] {P Q : Batch X m}
    (b : SameProcess P Q) {v : X → ℂ} (uv : mass v = 1) :
    Coupled SameResult
      (P.draw v uv (fun t => if P.value t then some (Packet.pack (P.run v t)) else none))
      (Q.draw v uv (fun t => if Q.value t then some (Packet.pack (Q.run v t)) else none)) := by
  refine b.draw (Phase.refl _) uv uv ?_
  intro a b he h
  rw [he]
  split
  · exact .accept h.normalize
  · exact .reject

theorem candidate_same {s : Panel m} {t : Relay.Panel m} (ok : ∀ j, Matches (s j) (t j))
    {p q : Supplies m} (hp : ∀ u, SamePacket (p u) (q u)) :
    Coupled SameResult (candidate s p) (Relay.candidate t q) :=
  select_same (raw_same ok hp) (initial_mass m)

theorem attempt_same {s : Panel m} {t : Relay.Panel m} (ok : ∀ j, Matches (s j) (t j))
    {C D : QRM15Point → Draw (Packet m)} (hc : ∀ u, Coupled SamePacket (C u) (D u)) :
    Coupled SameResult (attempt s C) (Relay.attempt t D) :=
  (Coupled.all (Storage.prepare_same ok hc)).bind fun _ _ h => candidate_same ok h

theorem retry_same {s : Retry → Panel m} {t : Retry → Relay.Panel m}
    (ok : ∀ c j, Matches (s c j) (t c j))
    {C D : Retry → QRM15Point → Draw (Packet m)} (hc : ∀ c u, Coupled SamePacket (C c u) (D c u)) :
    Coupled SamePacket (retry s C) (Relay.retry t D) :=
  (Coupled.all fun c => attempt_same (ok c) (hc c)).map fun _ _ h => first_same h

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
