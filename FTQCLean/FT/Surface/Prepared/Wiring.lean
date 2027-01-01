/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Origins
import FTQCLean.FT.Surface.Prepared.Line

/-!
# Keeping the original memory, readout and surgery wiring

Resource errors affect only the Bell-input pulses and their own
extra origins. The active circuit and spectator marks are drawn
directly from the preallocated physical locations.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Scanned.Wiring (Used Admitted)
open Bell (Contact Pulse)

namespace Route

variable {K : ℕ} {Ω A B : Type} [Fintype A] [Fintype B]
    (path : Ω → Finset (Space K A B)) (L : Ω → Space K A B → Stamp)

open Scanned.Wiring (original reduced)
open Relay.Ledger (ends)
open Relay.Ledger.Growth (First Second)
open Bell (Allowed packMask)

variable [DecidableEq B]

open Relay.Ledger (row portPath)
open Initialization (Square)

noncomputable def device (ω : Ω) (a : A) :=
  Scanned.Wiring.line (base path) (stamps path L) ω (core a)

noncomputable def slot (ω : Ω) (a : A) :=
  Relay.Ledger.row (history path L) (comparison path L) ω (core a)

omit [DecidableEq B] in
theorem direct_eq (ω : Ω) (a : Channel A) :
    Scanned.Wiring.directDraw (mixed path L) (labels path L) ω a =
      Scanned.Wiring.directDraw (base path) (stamps path L) ω a := by
  have h : Bell.firstPath (portPath (original (mixed path L)) a) =
      Bell.firstPath (portPath (original (base path)) a) := by
    funext u
    ext e
    simp only [Bell.firstPath, mem_toLeft, portPath, Relay.Ledger.mem_restrict]
    exact ordinary path L u (.inl (a, e))
  unfold Scanned.Wiring.directDraw Relay.Ledger.Port.original
  erw [h]
  rfl

omit [DecidableEq B] in
theorem merged_eq (ω : Ω) (a : Channel A) :
    Scanned.Wiring.circuit (mixed path L) (labels path L) ω a =
      Scanned.Wiring.circuit (base path) (stamps path L) ω a := by
  have h : Scanned.Wiring.sub (mixed path L) a = Scanned.Wiring.sub (base path) a := by
    funext u
    ext e
    simp only [Scanned.Wiring.sub, Relay.Ledger.mem_restrict]
    exact external path L u a e
  unfold Scanned.Wiring.circuit
  rw [h]
  rfl

noncomputable def aligned (ω : Ω) (a : A) : Scanned.Line (K + 1) :=
  { device path L ω a with last := Bell.packet (marked path L ω (.inl (core a))) }

theorem matches_row (ω : Ω) (a : A) :
    Scanned.Matches (aligned path L ω a) (slot path L ω a) := by
  have m := Scanned.Wiring.line_matches (mixed path L) (labels path L) ω (core a)
  have eq : Scanned.Wiring.line (mixed path L) (labels path L) ω (core a) =
      aligned path L ω a := by
    unfold aligned device Scanned.Wiring.line
    simp only [direct_eq, merged_eq]
    rfl
  rw [eq] at m
  exact m

noncomputable def port (ω : Ω) (v : Inputs K A B) (a : A) : Line (K + 1) :=
  let d := device path L ω a
  let pair (p : Bool) := pairBlock (v (Job.ancilla a p false)) (v (Job.ancilla a p true))
  ⟨d.memory, d.mask, ⟨d.last, pair true, pair false⟩, d.merge, fun z => v (Job.extra a z)⟩

end Route

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
