/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Couple

/-!
# Reading a native instruction from the ledger

A line contains only two physical scan ledgers, a readout mask
and the Bell terminal. The comparison history and the augmented
path do not enter the implementation.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Memory.Extraction (DeviceDraw MemoryDraw Plan Beat)
open Relay.Ledger
open Bell (EndDraw)

/-- All four fields are determined by physical marks before any choice
of action, including the orientation of a merge. -/
structure Line (m : ℕ) where
  memory : MemoryDraw m m
  mask : PatchWord m
  last : EndDraw m
  merge : Merged.Ledger m m

structure Matches {m : ℕ} (s : Line m) (r : Relay.Row m) : Prop where
  memory : DeviceDraw.memory r.base = s.memory
  mask : Bell.readMask r.base = s.mask
  last : r.last = s.last
  merge : (DeviceDraw.device r.base).merge = Merged.history s.merge

namespace Wiring

attribute [local instance] Relay.Ledger.Port.eqInstruction

variable {Ω A B : Type} {K : ℕ} (path : Ω → Finset (All K A B)) (L : Marks Ω K A B)

variable [Fintype A] [Fintype B]

noncomputable def directDraw (ω : Ω) (a : A) := Plan.draw
  (Port.original (portPath (original path) a))
  (fun u => (Port.table (K + 1)).expand (fun e => L u (.inl (.inl (.inl (a, e)))))) ω

variable [DecidableEq A] [DecidableEq B]

noncomputable def line (ω : Ω) (a : A) : Line (K + 1) where
  memory v := directDraw path L ω a (.inr (.inl v))
  mask := F2.indicator (univ.filter fun q =>
    (directDraw path L ω a (.inr (.inr q)) Memory.Extraction.single).1.1 ≠ 0)
  last := Bell.packets (original path ω) (fun t => L ω (.inl (.inr t))) (.inl a)
  merge := circuit path L ω a

abbrev Other (m : ℕ) :=
  Layout.Frames (Patches m) (SurfaceMergeXCheck m) (OldZ m) m ⊕ SurfaceQubit m

omit [DecidableEq A] [DecidableEq B] in
theorem same_events (ω : Ω) (a : A) (v : Other (K + 1)) (t : Beat) :
    (Sum.inr v, t) ∈ Port.original (portPath (reduced path) a) ω ↔
      (Sum.inr v, t) ∈ Port.original (portPath (original path) a) ω := by
  simp only [Port.original, Memory.Extraction.Reservation.path, mem_map, Bell.firstPath]
  constructor
  · rintro ⟨e, he, eq⟩
    have hit := (mem_restrict (devicePort (K := K) (B := B) a) (reduced path) ω (.inl e)).mp
      (mem_toLeft.mp he)
    rcases classify path ω _ hit with h|⟨j, o, _, h⟩
    · exact ⟨e, mem_toLeft.mpr ((mem_restrict ..).mpr (mem_toLeft.mpr h)), eq⟩
    obtain ⟨_, e'⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inl.inj h))
    change e = oldSlot o at e'
    subst e
    have b := congrArg Prod.fst eq
    contradiction
  · rintro ⟨e, he, eq⟩
    have hit := (mem_restrict (devicePort (K := K) (B := B) a) (original path) ω (.inl e)).mp
      (mem_toLeft.mp he)
    exact ⟨e, mem_toLeft.mpr ((mem_restrict ..).mpr (mem_union_left _ hit)), eq⟩

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
theorem same_pulses (ω : Ω) (u : Bell.Endpoint (Index K A B) (K + 1)) :
    Sum.inr u ∈ reduced path ω ↔ Sum.inr u ∈ original path ω := by
  constructor
  · intro hu
    rcases classify path ω _ hu with h|⟨_, _, _, h⟩
    · exact mem_toLeft.mpr h
    · contradiction
  · exact fun h => mem_union_left _ h

theorem line_matches (ω : Ω) (a : A) :
    Matches (line path L ω a) (Relay.Ledger.row (reduced path) (labels path L) ω a) := by
  let r := Relay.Ledger.row (reduced path) (labels path L) ω a
  have st (v : Other (K + 1)) (t : Beat) :
      r.base.stamp (.inr v) t = directDraw path L ω a (.inr v) t := by
    change (if (Sum.inr v, t) ∈ Port.original (portPath (reduced path) a) ω then
        (Port.table (K + 1)).expand
          (fun e => L ω (.inl (.inl (.inl (a, e))))) (.inr v) t else 0) = _
    rw [directDraw, Plan.draw]
    exact if_congr (same_events path ω a v t) rfl rfl
  refine ⟨funext fun v => funext (st (.inl v)), ?_, ?_, row_merge path L ω a⟩
  · change F2.indicator (univ.filter fun q =>
      (r.base.stamp (.inr (.inr q)) Memory.Extraction.single).1.1 ≠ 0) = _
    simp only [st]
    rfl
  · apply congrArg Bell.packet
    funext q t
    simp only [Bell.stampAt, same_pulses, labels]

end Wiring

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
