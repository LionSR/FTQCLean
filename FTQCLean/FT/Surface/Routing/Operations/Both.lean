/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Parts

/-!
# Juxtaposition of disjoint occurrence tables

Keep both operand positions when passing to a larger address
space. Nothing at a left address can use a pin on the right
until a separate connecting link has been supplied.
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

namespace Wiring

variable {A B : Type} (F : Matching (Pin A)) (G : Matching (Pin B))

def left : Pin A ↪ Pin (A ⊕ B) := pins (Layout.left _ _)
def right : Pin B ↪ Pin (A ⊕ B) := pins (Layout.right _ _)

private def blocks : Bool → Part (Pin (A ⊕ B))
  | false => ⟨_, left, F⟩
  | true => ⟨_, right, G⟩

private theorem apart : Part.separate (blocks F G) := by
  rintro (_|_) (_|_) a b e
  · rfl
  · exact (Sum.inl_ne_inr (Prod.mk.inj e).1).elim
  · exact (Sum.inr_ne_inl (Prod.mk.inj e).1).elim
  rfl

def both := Part.parallel (blocks F G) (apart F G)

variable {F G}

theorem timed_both {t : Pin (A ⊕ B) → ℕ}
    (h : F.timed (t ∘ left)) (g : G.timed (t ∘ right)) : (both F G).timed t := by
  apply Part.timed
  rintro (_|_)
  · exact h
  exact g

theorem left_link (G : Matching (Pin B)) {a b : Pin A} (h : F.edge a b) :
    (both F G).edge (left a) (left b) :=
  Part.link _ (apart F G) (i := false) (a := a) (b := b) h

theorem right_link (F : Matching (Pin A)) {a b : Pin B} (h : G.edge a b) :
    (both F G).edge (right a) (right b) :=
  Part.link _ (apart F G) (i := true) (a := a) (b := b) h

theorem left_in (G : Matching (Pin B)) {a : Pin A} (h : F.source a) :
    (both F G).source (left a) :=
  Part.source _ (apart F G) (i := false) (a := a) h

theorem left_out (G : Matching (Pin B)) {a : Pin A} (h : F.sink a) :
    (both F G).sink (left a) :=
  Part.sink _ (apart F G) (i := false) (a := a) h

theorem right_in (F : Matching (Pin A)) {a : Pin B} (h : G.source a) :
    (both F G).source (right a) :=
  Part.source _ (apart F G) (i := true) (a := a) h

theorem right_out (F : Matching (Pin A)) {a : Pin B} (h : G.sink a) :
    (both F G).sink (right a) :=
  Part.sink _ (apart F G) (i := true) (a := a) h

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
