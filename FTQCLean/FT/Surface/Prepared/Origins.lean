/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Pulses

/-!
# A newly prepared patch can enter an arbitrary live register

Every startup patch, reset, fallback and waiting companion is
represented by a separate frame origin. Its only nonzero comparison
mark can be on the left output feedback, so the release there is
exactly the residual of the preparation.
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

noncomputable def history := reduced (mixed path L)

noncomputable def comparison :=
  Scanned.Wiring.labels (mixed path L) (labels path L)

noncomputable def origins (ω : Ω) : LineIndex K A B → Bell.EndDraw (K + 1) :=
  ends (history path L) (comparison path L) ω

theorem origins_eq (ω : Ω) (i : LineIndex K A B) :
    origins path L ω i = Bell.packet (marked path L ω i) :=
  congrArg Bell.packet (projected path L ω i)

theorem release {P : Type} (f : P → Pulse → Stamp)
    (h : ∀ q t, t ≠ .feedback → f q t = 0) :
    (Bell.packet f).release =
      (fun u => (f u .feedback).1.1, fun u => (f u .feedback).1.2) := by
  have hy (t : Pulse) (ht : t ≠ .feedback) : (fun p => f p t) = 0 :=
    funext fun q => h q t ht
  have zero (q : P) (t : Pulse) (ht : t ≠ .feedback) : f q t = 0 :=
    congrFun (hy t ht) q
  apply Prod.ext <;> funext q <;>
    simp [Bell.Draw.release, Bell.Draw.total, Bell.packet, Bell.layer, Bell.carryNext,
      Bell.carryFirst, Bell.residual, Bell.consume, Bell.create, zero]

theorem extra_frame (ω : Ω) (a : A) (z : Extra) :
    Bell.side (origins path L ω (aux a z)).release false =
      residual path L ω (Job.extra a z) := by
  have h (u : Patches (K + 1)) (t : Pulse) (ht : t ≠ .feedback) :
      marked path L ω (aux a z) u t = 0 := by
    rw [marked_eq, blank, only_feedback _ a z u t ht, zero_add]
  have f (u : SurfaceQubit (K + 1)) := injected path L ω (Job.extra a z) u
  dsimp only at f
  rw [origins_eq, release _ h]
  have g (u : SurfaceQubit (K + 1)) :
      marked path L ω (aux a z) (.inl u) .feedback =
        (((residual path L ω (Job.extra a z)).1 u, (residual path L ω (Job.extra a z)).2 u), 0) :=
    (f u).trans (by rw [show index (Job.extra (K := K) (B := B) a z) = aux a z from rfl,
      blank, zero_add])
  apply Prod.ext <;> funext p <;> simp [Bell.side, g]

theorem by_left {R : Type} {m : ℕ} (D : R → Bell.EndDraw m) (i : R) {a : Bell.Single m}
    (h : Bell.side (D i).release false = a) : Allowed D a :=
  ⟨some (i, false, false), h⟩

theorem allowed (ω : Ω) (a : A) (z : Extra) :
    Allowed (origins path L ω) (residual path L ω (Job.extra a z)) :=
  by_left _ (aux a z) (extra_frame path L ω a z)

end Route

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
