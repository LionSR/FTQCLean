/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Clock.Seed

/-!
# Native leaf events on the original draw

This includes the fifteen raw-encoder idles, both outputs of each
encoder CNOT, all extraction locations and the terminal pulse table
for every potential growth strip.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace Seed
open Route (Existing Space keep base stamps)
open Scanned.Wiring (original)
open Relay.Ledger (seedPort seedPath SeedSpace LeafEvent)
open Relay.Ledger.Growth (First Second)
open Memory.Extraction (rectRound GrowthDraw LeafDraw)
open Bell (Pulse)

variable {K : ℕ} {Ω A B : Type}
variable [Fintype A] [Fintype B]
    (path : Ω → Finset (Space K A B)) (L : Ω → Space K A B → Stamp)
variable [DecidableEq B] (ω : Ω) (v : Inputs K A B) (b : B)

open scoped Relay.Ledger.Growth

omit [DecidableEq B] in
theorem encoder_at (e : LeafEvent K) :
    let t := (Relay.Ledger.Growth.table K).place e
    (Route.encoder path (fuse L) ω b).stamp t.1 t.2 = strike path L ω b (.inl e) := by
  let : DecidableEq (Relay.Ledger.Growth.table K).Event := Relay.Ledger.leafEq K
  let x : Existing K A B := includeSeed b (.inl e)
  have h := (Relay.Ledger.Growth.table K).occurs
    (Bell.firstPath (seedPath (original (base path)) b))
    (fun u z => Route.leafLabels path (fuse L) b u (.inl z)) ω e
  refine h.trans ?_
  have key : e ∈ Bell.firstPath (seedPath (original (base path)) b) ω ↔
      keep x ∈ base path ω := by
    simp only [Bell.firstPath, mem_toLeft, seedPath, Relay.Ledger.mem_restrict, original]
    rfl
  have saved := seed_at path L ω b (.inl e)
  by_cases k : keep x ∈ base path ω
  · exact (ite_eq_left (key.mpr k)).trans saved
  refine (ite_eq_right (mt key.mp k)).trans ?_
  exact (ite_eq_right k).symm.trans saved

theorem pulse_at (i : Fin K) (q : Patches (K + 1)) (t : Pulse) :
    Route.native path (fuse L) ω (.inr (b, i)) q t =
      strike path L ω b (.inr ((i, q), t)) := by
  let x : Existing K A B := includeSeed b (.inr ((i, q), t))
  have saved := seed_at path L ω b (.inr ((i, q), t))
  simp only [Route.native, Bell.stampAt, original, mem_toLeft]
  split
  · exact saved
  · next h =>
    have k : keep x ∉ base path ω := h
    exact (ite_eq_right k).symm.trans saved

theorem raw (u : Raw.Idle.Address) :
    (Route.leaf path (fuse L) ω v b).raw u =
      strike path L ω b (.inl (.inl (Raw.Idle.index u))) :=
  encoder_at path L ω b (.inl (Raw.Idle.index u))

end Seed

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
