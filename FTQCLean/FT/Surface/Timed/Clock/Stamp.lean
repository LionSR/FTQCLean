/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Clock.Address

/-!
# Physical values at the timed sites

Each native matching, check, idle and terminal label is looked up
at its fixed reservation. The joint mark is unchanged if the site
is in the sampled set. These equations hold even on bad seeds.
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
open Bell (Pulse)
open Memory.Extraction (pairRound)
open Scanned.Wiring (original)
open Relay.Ledger (portPath)
variable [Fintype A] [Fintype B]
    (path : Ω → Finset (Space K A B)) (L : Ω → Space K A B → Stamp)

noncomputable def strike (ω : Ω) (a : A) (e : Local K) : Stamp :=
  if address (a, e) ∈ path ω then L ω (address (a, e)) else 0

variable [DecidableEq B] (ω : Ω) (v : Inputs K A B) (a : A)

theorem on_pair (e : Recovery K) :
    let d := (pairRound (K + 1)).embed (K + 1) e
    (Route.port path (fuse L) ω v a).memory d.1 d.2 = strike path L ω a (.inl e) := by
  let : DecidableEq (Relay.Ledger.Port.table (K + 1)).Event := Relay.Ledger.portEq _
  let x : Existing K A B := pairSite a e
  let i : Relay.Ledger.PortEvent (K + 1) := .inr (.inl e)
  have he := (Relay.Ledger.Port.table (K + 1)).occurs
    (Bell.firstPath (portPath (original (base path)) (core a)))
    (fun u z => stamps path (fuse L) u (.inl (.inl (.inl (core a, z))))) ω i
  refine Eq.trans he ?_
  have key : i ∈ Bell.firstPath (portPath (original (base path)) (core a)) ω ↔
      keep x ∈ base path ω := by
    simp only [Bell.firstPath, mem_toLeft, portPath, Relay.Ledger.mem_restrict, original]
    rfl
  by_cases k : keep x ∈ base path ω
  · refine (ite_eq_left (key.mpr k)).trans ?_
    have z := (Route.retained path ω x).mp k
    change stamps path (fuse L) ω (keep x) = _
    rw [stamps, ite_eq_left k, Route.saved, strike]
    exact (ite_eq_left (show address (a, Sum.inl e) ∈ path ω from z)).symm
  · refine (ite_eq_right (mt key.mp k)).trans ?_
    have z := mt (Route.retained path ω x).mpr k
    exact (ite_eq_right (show address (a, Sum.inl e) ∉ path ω from z)).symm

theorem on_merge (e : Join K) :
    let d := (Merged.checks (K + 1)).embed (K + 1) e
    (Route.port path (fuse L) ω v a).merge d.1 d.2 =
      strike path L ω a (.inr (.inl e)) :=
  Route.merged path (fuse L) ω v a e

theorem on_pulse :
    (Route.port path (fuse L) ω v a).station.base =
      Bell.packet (fun q t => strike path L ω a (.inr (.inr (q, t)))) :=
  packet_at path L ω v a

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
