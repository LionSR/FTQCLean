/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Fuse

/-!
# Physical occurrence at the fused destructive boundary

Every terminal data coordinate, including each wire measured in the
final layer, receives its arbitrary X and Z marks from the original
physical draw. These addresses are disjoint across ports and pulses.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Route (Existing Space Address keep core base stamps)
open Bell (Pulse)
open Memory.Extraction (Plan single)
open Scanned.Wiring (directDraw)

variable {K : ℕ} {Ω A B : Type}

def pulse (a : A) (q : Patches (K + 1)) (t : Pulse) : Existing K A B :=
  ⟨.inl (.inr ((.inl a, q), t)), fun _ _ h => Sum.inr_ne_inl (Sum.inl.inj h)⟩

theorem separate {a b : A} {q z : Patches (K + 1)} {t u : Pulse}
    (e : pulse (B := B) a q t = pulse b z u) : a = b ∧ q = z ∧ t = u := by
  have h := Prod.mk.inj (Sum.inr.inj (Sum.inl.inj (congrArg Subtype.val e)))
  exact ⟨Sum.inl.inj (Prod.mk.inj h.1).1, (Prod.mk.inj h.1).2, h.2⟩

variable [Fintype A] [Fintype B]
    (path : Ω → Finset (Space K A B)) (L : Ω → Space K A B → Stamp)

noncomputable def mark (ω : Ω) (a : A) (q : Patches (K + 1)) (t : Pulse) : Stamp :=
  if Sum.inl (pulse a q t) ∈ path ω then L ω (.inl (pulse a q t)) else 0

theorem packet_at [DecidableEq B] (ω : Ω) (v : Inputs K A B) (a : A) :
    (Route.port path (fuse L) ω v a).station.base = Bell.packet (mark path L ω a) := by
  apply congrArg Bell.packet
  funext q t
  let x : Existing K A B := pulse a q t
  simp only [Bell.stampAt, Scanned.Wiring.original, mem_toLeft]
  split
  · next he =>
    have k : keep x ∈ base path ω := he
    have h := (Route.retained path ω x).mp k
    change stamps path (fuse L) ω (keep x) = _
    rw [stamps, ite_eq_left k, Route.saved, mark, ite_eq_left h]
    rfl
  · next he =>
    have k : keep x ∉ base path ω := he
    have h := mt (Route.retained path ω x).mpr k
    rw [mark, ite_eq_right h]

theorem feedback [DecidableEq B] (ω : Ω) (v : Inputs K A B) (a : A)
    (q : Patches (K + 1)) :
    let d := (Route.port path (fuse L) ω v a).station.base.feedback
    (d.1 q, d.2 q) = (mark path L ω a q .feedback).1 := by
  rw [packet_at]
  rfl

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
