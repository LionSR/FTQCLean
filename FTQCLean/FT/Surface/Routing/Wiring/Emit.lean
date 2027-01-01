/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.Finish

/-!
# The actual wire endpoints of every delivered square patch

Line outputs, extra preparations and grown leaves have disjoint
physical addresses. A folded pulse can have two distinct legs at
one address. No allocation is made for a virtual syndrome.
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

abbrev Q (K : ℕ) := SurfaceQubit (K + 1)
abbrev Port (K r n k : ℕ) := PortIndex K r n k
abbrev Product (K r n k : ℕ) :=
  (Port K r n k × Bool) ⊕ (Port K r n k × Extra) ⊕ Seeds r k

def side {m : ℕ} : Bool → SurfaceQubit m → Patches m
  | false, q => .inl q
  | true, q => .inr q

theorem side_unique {m : ℕ} {b c : Bool} {q v : SurfaceQubit m} (e : side b q = side c v) :
    b = c ∧ q = v := by cases b <;> cases c <;> simp_all [side]

noncomputable def squareWire (a : Port K r n k) (x : Aim) (q : Q K) : Leg K r n k :=
  let e := finish (K + 1) (purpose x) q
  (.inr (.inr ⟨.inl (a, x), e.1⟩), e.2)

theorem square_unique {a b : Port K r n k} {x y : Aim} {q v : Q K}
    (e : squareWire a x q = squareWire b y v) : a = b ∧ x = y ∧ q = v := by
  obtain ⟨h, l⟩ := Prod.mk.inj e
  have j := Sum.inr.inj (Sum.inr.inj h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj (congrArg Sigma.fst j))
  exact ⟨rfl, rfl, (finish (K + 1) (purpose x)).injective
    (Prod.ext (eq_of_heq (Sigma.mk.inj j).2) l)⟩

noncomputable def leafWire (b : Seeds r k) (q : Q K) : Leg K r n k :=
  (.inr (.inl (b, (leaf K q).1)), (leaf K q).2)

noncomputable def emit : Product K r n k → Q K → Leg K r n k
  | .inl (a, b), q => (.inl (a, .inr (.inr (side b q, .feedback))), false)
  | .inr (.inl (a, x)), q => squareWire a (.inr x) q
  | .inr (.inr b), q => leafWire b q

theorem emit_unique {a b : Product K r n k} {q v : Q K} (e : emit a q = emit b v) :
    a = b ∧ q = v := by
  rcases a with ⟨a, s⟩|⟨a, x⟩|a <;> rcases b with ⟨b, t⟩|⟨b, y⟩|b <;>
    try exact (Sum.inl_ne_inr (Prod.mk.inj e).1).elim
  all_goals try exact (Sum.inr_ne_inl (Prod.mk.inj e).1).elim
  · obtain ⟨rfl, h⟩ := Prod.mk.inj (Sum.inl.inj (Prod.mk.inj e).1)
    obtain ⟨rfl, rfl⟩ := side_unique (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).1
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, h, rfl⟩ := square_unique e
    cases Sum.inr.inj h
    exact ⟨rfl, rfl⟩
  · exact (Sum.inr_ne_inl (Sum.inr.inj (Prod.mk.inj e).1)).elim
  · exact (Sum.inl_ne_inr (Sum.inr.inj (Prod.mk.inj e).1)).elim
  obtain ⟨rfl, h⟩ := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Prod.mk.inj e).1))
  exact ⟨rfl, (leaf K).injective (Prod.ext h (Prod.mk.inj e).2)⟩

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
