/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Combined

/-!
# What the comparison sees at each physical slot

Insertion changes only the requested terminal pulses. For the native
locations, masks and contact graphs outside the terminals, both the
marked path and all labels are unchanged.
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

def real (i : LineIndex K A B) := ∀ a z, i ≠ aux a z

omit [Fintype A] [Fintype B] in
theorem main (a : A) : real (K := K) (B := B) (.inl (core a)) := by
  intro x z e
  cases (Prod.mk.inj (Sum.inl.inj e)).2

omit [Fintype A] [Fintype B] in
theorem plant (b : B) (i : Fin K) : real (A := A) (K := K) (.inr (b, i)) :=
  fun _ _ => Sum.inr_ne_inl

theorem ordinary (ω : Ω) (x : Relay.Ledger.Base K (Channel A) B) :
    Sum.inl x ∈ original (mixed path L) ω ↔ Sum.inl x ∈ original (base path) ω := by
  rw [original, original, mem_toLeft, mem_toLeft]
  exact plain _ _ _ (fun _ e => Sum.inr_ne_inl (Sum.inl.inj e))

theorem external (ω : Ω) (a : Channel A) (e : Scanned.Wiring.Event K) :
    Sum.inr (a, e) ∈ mixed path L ω ↔ Sum.inr (a, e) ∈ base path ω :=
  plain _ _ _ (fun _ h => Sum.inl_ne_inr h)

noncomputable instance eqChannel (A : Type) : DecidableEq (Channel A) := Classical.decEq _

variable [DecidableEq B]

noncomputable def native (ω : Ω) (i : LineIndex K A B) :=
  Bell.stampAt (original (base path) ω) (fun e => stamps path L ω (cell e)) i

noncomputable def marked (ω : Ω) (i : LineIndex K A B) :=
  Bell.stampAt (original (mixed path L) ω) (fun e => labels path L ω (cell e)) i

theorem marked_eq (ω : Ω) (i : LineIndex K A B) (u : Patches (K + 1)) (t : Pulse) :
    marked path L ω i u t = native path L ω i u t + delta (residual path L ω) ((i, u), t) := by
  let e : End K A B := ((i, u), t)
  simp only [marked, native, Bell.stampAt, original, mem_toLeft]
  change (if cell e ∈ mixed path L ω then
      stamps path L ω (cell e) + delta (residual path L ω) e else 0) =
    (if cell e ∈ base path ω then stamps path L ω (cell e) else 0) +
      delta (residual path L ω) e
  by_cases h : cell e ∈ base path ω
  · rw [ite_eq_left h, ite_eq_left (show cell e ∈ mixed path L ω from mem_union_left _ h)]
  have off : stamps path L ω (cell e) = 0 := ite_eq_right h
  rw [ite_eq_right h, off, zero_add]
  split
  · rfl
  next he => exact (of_not_not (fun hn => he (delta_seen _ _ _ hn))).symm

theorem projected (ω : Ω) (i : LineIndex K A B) :
    Bell.stampAt (reduced (mixed path L) ω)
      (fun e => labels path L ω (cell e)) i = marked path L ω i := by
  funext u t
  simp only [Bell.stampAt, marked, Scanned.Wiring.same_pulses]

theorem blank (ω : Ω) (a : A) (z : Extra) (u : Patches (K + 1)) (t : Pulse) :
    native path L ω (aux a z) u t = 0 :=
  ite_eq_right (fun h => no_aux path ω a z u t (mem_toLeft.mp h))

end Route

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
