/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Bounds

/-!
# Combining disjoint sets of physical links

Sources and targets need separate disjointness checks. A carrier
can be the target of one link and the source of the next. The
construction includes births and discards at either end.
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

/-- An injectively labelled family of simultaneous or successive links. -/
structure Links (K r n k : ℕ) (I : Type) where
  left : I ↪ Leg K r n k
  right : I ↪ Leg K r n k
  adjacent : ∀ i, instant (right i) = instant (left i) + 1

namespace Links

variable {I J : Type} (L : Links K r n k I) (R : Links K r n k J)

def Compatible := (∀ i j, L.left i ≠ R.left j) ∧ (∀ i j, L.right i ≠ R.right j)

def combine {T : Type} (a : I ↪ T) (b : J ↪ T) (h : ∀ i j, a i ≠ b j) :
    I ⊕ J ↪ T where
  toFun := Sum.elim a b
  inj' := by
    rintro (i|j) (u|v) e
    · exact congrArg Sum.inl (a.injective e)
    · exact (h i v e).elim
    · exact (h u j e.symm).elim
    exact congrArg Sum.inr (b.injective e)

def join (h : L.Compatible R) : Links K r n k (I ⊕ J) where
  left := combine L.left R.left h.1
  right := combine L.right R.right h.2
  adjacent := by
    rintro (i|j)
    · exact L.adjacent i
    exact R.adjacent j

def flow (extra : Leg K r n k → Prop) : Flow K r n k where
  used x := extra x ∨ (∃ i, L.left i = x) ∨ ∃ i, L.right i = x
  link a b := ∃ i, L.left i = a ∧ L.right i = b
  connected := by
    rintro a b ⟨i, rfl, rfl⟩
    exact ⟨.inr (.inl ⟨i, rfl⟩), .inr (.inr ⟨i, rfl⟩)⟩
  next := by
    rintro a b ⟨i, rfl, rfl⟩
    exact L.adjacent i
  forward := by
    rintro a b c ⟨i, rfl, rfl⟩ ⟨j, h, rfl⟩
    exact congrArg L.right (L.left.injective h).symm
  backward := by
    rintro a b c ⟨i, rfl, rfl⟩ ⟨j, rfl, h⟩
    exact congrArg L.left (L.right.injective h).symm

theorem keep (h : L.Compatible R) (extra : Leg K r n k → Prop) (i : I) :
    let C := (L.join R h).flow extra
    C.link (L.left i) (L.right i) ∧ C.wire (L.left i) = C.wire (L.right i) := by
  intro C
  have m : C.link (L.left i) (L.right i) := ⟨.inl i, rfl, rfl⟩
  exact ⟨m, (C.handoff m).symm⟩

end Links

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
