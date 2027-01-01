/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Standby

/-!
# A disjoint path through the actual standby ports

No two steps read the same feedback or partner. The last right
patch leaves storage at the instant of the consuming read.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

namespace PatchWire

open Calendar (Key)

open Relay.Tree (slot child)

variable {d t : ℕ}

namespace Standby

variable (P : Plant K r n k t (d + 1)) (c : Retry) (u : QRM15Point)
    (Q₀ : Parcel K r n k (t + duration K d))

variable (h : Q₀.net.region ⊆ (P.sub c u).region)

include h in
theorem unique (i : Fin (Hold.delay u)) : Function.Injective (give P c u Q₀ i) := by
  have dis : companion P c u ≠ Q₀.source := by
    intro e
    have q : placeOf (companion P c u) ∈ P.stand c u := reserve P c u _
    rw [e] at q
    exact Set.disjoint_left.mp (P.apart_store c u) (h Q₀.free.1) q
  rcases i with ⟨_|j, hj⟩
  · rintro (_|_) (_|_) e
    · rfl
    · exact (dis e).elim
    · exact (dis e.symm).elim
    rfl
  exact fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).2

def links (h : Q₀.net.region ⊆ (P.sub c u).region)
    : Contacts K r n k (Fin (Hold.delay u) × Bool) where
  fromPatch := {
    toFun x := give P c u Q₀ x.1 x.2
    inj' := by
      rintro ⟨i, a⟩ ⟨j, b⟩ e
      have eq : i = j := (cut K (t + duration K d) (Hold.delay u)).injective
        ((when_ready P c u Q₀ i a).symm.trans ((congrArg ready e).trans (when_ready P c u Q₀ j b)))
      subst j
      exact Prod.ext rfl (unique P c u Q₀ h i e) }
  toPatch := {
    toFun x := (row P c u x.1, x.2)
    inj' := by
      rintro ⟨i, a⟩ ⟨j, b⟩ e
      have g := Prod.mk.inj e
      exact Prod.ext (Hold.unique u (P.line_injective c g.1)) g.2 }
  surgery _ := false
  rename x := label u Q₀ x.1 x.2
  delivered x := (when_ready P c u Q₀ x.1 x.2).trans (start P c u x.1).symm

theorem fits : Extension Q₀.net (P.stand c u) (links P c u Q₀ h) where
  fresh := (P.apart_store c u).mono_left h
  send := by
    rintro ⟨⟨_|j, hj⟩, b⟩
    · cases b
      · exact Or.inl (reserve P c u (Storage.beginAt u))
      exact Or.inr Q₀.free
    exact Or.inl (reserve P c u ⟨j, by omega⟩)
  into x := reserve P c u x.1
  uniform _ _ _ := rfl

noncomputable def last (u : QRM15Point) : Fin (Hold.delay u) :=
  ⟨Hold.delay u - 1, by have := (Hold.delay_bounds u).1; omega⟩

noncomputable def kept : Product K r n k := .inl (row P c u (last u), true)

theorem arrival :
    ready (kept P c u) = t + duration K d + Hold.delay u * span (K + 1) := by
  change Epoch.begins (row P c u (last u)) + span (K + 1) = _
  rw [start]
  change t + duration K d + (Hold.delay u - 1) * span (K + 1) + span (K + 1) = _
  rw [add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel]
  exact (Storage.beginAt u).isLt

end Standby

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
