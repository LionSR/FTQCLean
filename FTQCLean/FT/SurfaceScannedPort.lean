/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceScannedWiring

/-!
# Exact restriction at a scanned surgery port

Every mark used by the comparison decoder survives restriction.
In particular there is no choice of an effective fault label to be
supplied by a user. The underlying circuit draw determines it.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Memory.Extraction (DeviceDraw)
open Relay.Ledger

namespace Wiring

variable {m : ℕ}

theorem on_more {f : Faults m m} {S U : Finset (Operation m m)}
    (h : f.On S) (e : S ⊆ U) : f.On U :=
  ⟨fun i a ha => e (h.1 i a ha), fun u hu => e (h.2.1 u hu), fun q hq => e (h.2.2 q hq)⟩

theorem clip_eq {f : Faults m m} {S : Finset (Operation m m)} (h : f.On S) :
    Layout.clip f S = f := by
  classical
  have hs : (Layout.clip f S).scan = f.scan := by
    funext i
    exact List.filter_eq_self.mpr fun a ha => decide_eq_true (h.1 i a ha)
  have he : (Layout.clip f S).extra = f.extra := by
    funext u
    by_cases hu : f.extra u = 0
    · simp [Layout.clip, hu]
    exact ite_eq_left (h.2.1 _ hu)
  have ht : (Layout.clip f S).terminal = f.terminal := by
    funext q
    by_cases hq : f.terminal q = 0
    · simp [Layout.clip, hq]
    exact ite_eq_left (h.2.2 _ hq)
  change (⟨(Layout.clip f S).scan, (Layout.clip f S).extra, (Layout.clip f S).terminal⟩ :
    Faults m m) = _
  rw [hs, he, ht]

variable {Ω A B : Type} {K : ℕ} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (path : Ω → Finset (All K A B)) (L : Marks Ω K A B)

noncomputable local instance eqInstruction (m : ℕ) : DecidableEq (Layout.Instruction m) :=
  Classical.decEq _

theorem accommodated (ω : Ω) (a : A) :
    touched path ω a ⊆
      DeviceDraw.seam (Relay.Ledger.row (reduced path) (labels path L) ω a).base := by
  intro o ho
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  apply decide_eq_true
  change (Sum.inl o, Memory.Extraction.single) ∈ Port.original (portPath (reduced path) a) ω
  apply mem_map.mpr
  refine ⟨oldSlot o, ?_, rfl⟩
  exact mem_toLeft.mpr ((mem_restrict ..).mpr (on_path path ω a o ho))

theorem row_merge (ω : Ω) (a : A) :
    (DeviceDraw.device (Relay.Ledger.row (reduced path) (labels path L) ω a).base).merge =
      Merged.history (circuit path L ω a) := by
  exact clip_eq (on_more (Merged.covered (sub path a) (bits L a) ω) (accommodated path L ω a))

end Wiring

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
