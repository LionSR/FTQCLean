/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Wiring

/-!
# Entering a protected port with sampled supplies

Only the support of the actual positive-weight preparation tapes is
used. All frame origins were fixed before those tapes were chosen.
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

variable {path L} {ω : Ω} {v : Inputs K A B}

omit [DecidableEq B] in
theorem square_at (h : Lands path L ω v) (a : A) (x : Aim) :
    Scanned.Phase (v (.inl (a, x))).ket
      (pa (residual path L ω (.inl (a, x))) *ᵥ Target.ket (K + 1) (purpose x).target) := by
  have e := h (.inl (a, x))
  rw [Job.goal] at e
  exact e

omit [DecidableEq B] in
theorem pair_at (h : Lands path L ω v) (a : A) (p : Bool) :
    Scanned.Phase (pairBlock (v (Job.ancilla a p false)) (v (Job.ancilla a p true))).ket
      (pa (both path L ω a p) *ᵥ Bell.pairKet (K + 1) (Kind.basis p).target) :=
  coupled_pair (square_at h a (.inl (p, false))) (square_at h a (.inl (p, true)))

theorem loaded (h : Lands path L ω v) (a : A) :
    (port path L ω v a).station.Loaded (Bell.pairKet (K + 1) .plus) (Bell.pairKet (K + 1) .zero)
      (slot path L ω a).last := by
  refine ⟨both path L ω a true, both path L ω a false, pair_at h a true, pair_at h a false, ?_⟩
  rw [(matches_row path L ω a).last]
  exact (register path L ω a).packet

theorem valid (h : Lands path L ω v)
    (ok : ¬ Relay.Ledger.BadRows (history path L) (comparison path L) ω) (a : A) :
    Valid (origins path L ω) (port path L ω v a) (slot path L ω a) := by
  have e := matches_row path L ω a
  exact ⟨Relay.Ledger.valid _ _ ok _, e.memory, e.mask, e.merge, loaded h a, fun z =>
    ⟨_, allowed path L ω a z, square_at h a (.inr z)⟩⟩

end Route

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
