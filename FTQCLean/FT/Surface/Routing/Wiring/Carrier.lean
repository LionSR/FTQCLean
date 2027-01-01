/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Routing

/-!
# A carrier keeps its physical name until retirement

Names can be reused. A continuing wire is neither moved nor
reborn to make room in the next layer. Along any branch the
allocator only reads the past and the current incoming links.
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

namespace Flow

variable (C : Flow K r n k)

variable {a b : Leg K r n k}

noncomputable def wire (a : Leg K r n k) := C.resolve (instant a) (place a)

theorem causal (D : Flow K r n k) (h : ∀ j < instant a, C.slice j = D.slice j) :
    C.wire a = D.wire a := by rw [wire, wire, C.history D _ h]

theorem distinct (e : instant a = instant b) (q : C.wire a = C.wire b) : a = b := by
  rw [wire, wire, ← e] at q
  exact at_layer e ((C.resolve _).injective q)

theorem handoff (h : C.link a b) : C.wire b = C.wire a := by
  rw [wire, C.next h, resolve, Equiv.trans_apply, C.picked _ _ _ ⟨h, rfl⟩]
  rfl

theorem reuse (pa : C.used a) (pb : C.used b) (e : instant b = instant a + 1)
    (h : C.wire b = C.wire a) : C.link a b ∨ C.retires a ∧ C.born b := by
  rcases C.retire_or_link pa with ra|⟨c, hc, _⟩
  · rcases C.birth_or_link pb with bb|⟨c, hc, _⟩
    · exact .inr ⟨ra, bb⟩
    have eq : c = a := C.distinct (Nat.add_right_cancel ((C.next hc).symm.trans e))
      ((C.handoff hc).symm.trans h)
    exact .inl (eq ▸ hc)
  have eq : c = b := C.distinct ((C.next hc).trans e.symm) ((C.handoff hc).trans h.symm)
  exact .inl (eq ▸ hc)

abbrev Chain := Relation.ReflTransGen C.link

theorem continuous (h : C.Chain a b) : C.wire a = C.wire b ∧ instant a ≤ instant b := by
  induction h with
  | refl => exact ⟨rfl, le_rfl⟩
  | tail _ link ih =>
    rw [C.handoff link, C.next link]
    exact ⟨ih.1, ih.2.trans (Nat.le_succ _)⟩

theorem carries_live (h : C.Chain a b) (t : ℕ) (ha : instant a ≤ t) (hb : t ≤ instant b) :
    ∃ u, instant u = t ∧ C.Chain a u ∧ C.Chain u b := by
  induction h with
  | refl => exact ⟨a, le_antisymm ha hb, .refl, .refl⟩
  | @tail c d past link ih =>
    by_cases e : instant d = t
    · exact ⟨d, e, .tail past link, .refl⟩
    have := C.next link
    obtain ⟨u, hu, h1, h2⟩ := ih (by omega)
    exact ⟨u, hu, h1, .tail h2 link⟩

end Flow

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
