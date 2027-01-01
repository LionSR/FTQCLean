/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Output

/-!
# One destructive read at terminal feedback

The measured patch already has a physical final feedback location
per data qubit. We use that location for noisy destructive readout
and disable the older stand-alone readout addresses, uniformly on
all branches. The original fault set still indexes the proof.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Route (Existing Space Address keep core base stamps)
attribute [local instance] Relay.Ledger.Port.eqInstruction
open Memory.Extraction (Plan single)
open Scanned.Wiring (directDraw)

variable {K : ℕ} {Ω A B : Type}

def redundant : Address K A B → Bool
  | .inl (.inl (.inl (_, .inr (.inr _)))) => true
  | _ => false

def fuse (L : Ω → Space K A B → Stamp) (ω : Ω) : Space K A B → Stamp
  | .inl i => if redundant (keep i) then 0 else L ω (.inl i)
  | .inr i => L ω (.inr i)

variable [Fintype A] [Fintype B]
    (path : Ω → Finset (Space K A B)) (L : Ω → Space K A B → Stamp)

theorem silence (ω : Ω) (z : Address K A B) (h : redundant z) :
    stamps path (fuse L) ω z = 0 := by
  rw [stamps]
  split
  · next he =>
    obtain ⟨i, _, rfl⟩ := mem_map.mp he
    rw [Route.saved, fuse, ite_eq_left h]
  · rfl

theorem no_extra (ω : Ω) (a : A) (q : SurfaceQubit (K + 1)) :
    directDraw (base path) (stamps path (fuse L)) ω (core a) (.inr (.inr q)) single = 0 := by
  rw [directDraw, Plan.draw]
  split
  · let e : (Relay.Ledger.Port.table (K + 1)).Event := .inr (.inr q)
    let f := fun x => stamps path (fuse L) ω (.inl (.inl (.inl (core a, x))))
    exact ((Relay.Ledger.Port.table (K + 1)).expand_at f e).trans (silence path L ω _ rfl)
  · rfl

theorem mask [DecidableEq B] (ω : Ω) (v : Inputs K A B) (a : A) :
    (Route.port path (fuse L) ω v a).mask = 0 := by
  change F2.indicator (univ.filter fun q =>
    (directDraw (base path) (stamps path (fuse L)) ω (core a) (.inr (.inr q)) single).1.1 ≠ 0) = 0
  funext q
  simp [no_extra]

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
