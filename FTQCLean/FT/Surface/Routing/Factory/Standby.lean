/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Zones

/-!
# Handoffs through the protected child wait

The zero companion is on the left of the stored pair, the selected
child on the right. Every subsequent recovery consumes the two
actual feedback outputs, including any residual displacement.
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

def row (i : Fin (Hold.delay u)) := P.line c (Hold.address u i)

theorem reserve (i : Fin (Hold.delay u)) : Sum.inl (row P c u i) ∈ P.stand c u := by
  let j : Fin 1146 := ⟨i.val, by have := (Hold.delay_bounds u).2; omega⟩
  exact ⟨j, rfl⟩

theorem start (i : Fin (Hold.delay u)) :
    Epoch.begins (row P c u i) = cut K (t + duration K d) (Hold.delay u) i :=
  P.begins c (Hold.address u i)

def companion : Product K r n k := .inr (.inl (row P c u (Storage.beginAt u), .inr (.inr false)))

theorem companion_time : ready (companion P c u) = t + duration K d :=
  (P.preparation c (Hold.address u (Storage.beginAt u)) (.inr (.inr (.inr false)))).trans
    (congrArg (t + ·) (Calendar.companion K d c u))

def give : Fin (Hold.delay u) → Bool → Product K r n k
  | ⟨0, _⟩, false => companion P c u
  | ⟨0, _⟩, true => Q₀.source
  | ⟨i + 1, h⟩, b => .inl (row P c u ⟨i, by omega⟩, b)

def label (i : Fin (Hold.delay u)) (b : Bool) : Equiv.Perm (Q K) :=
  if i.val = 0 ∧ b then Q₀.label else Equiv.refl _

theorem beginning (b : Bool) :
    give P c u Q₀ (Storage.beginAt u) b = if b then Q₀.source else companion P c u := by
  cases b <;> rfl

theorem when_ready (i : Fin (Hold.delay u)) (b : Bool) :
    ready (give P c u Q₀ i b) = cut K (t + duration K d) (Hold.delay u) i := by
  rcases i with ⟨_|j, h⟩
  · have g : t + duration K d = t + duration K d + 0 * span (K + 1) := by simp
    cases b
    · exact (companion_time P c u).trans g
    exact Q₀.release.trans g
  let a : Fin (Hold.delay u) := ⟨j, by omega⟩
  change Epoch.begins (row P c u a) + span (K + 1) =
    t + duration K d + (j + 1) * span (K + 1)
  rw [start]
  change t + duration K d + j * span (K + 1) + span (K + 1) = _
  rw [Nat.succ_mul, add_assoc]

end Standby

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
