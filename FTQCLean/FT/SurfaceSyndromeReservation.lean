/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeRestriction

/-!
# A typed table of physical occurrences

The codomain is the rectangular accounting table. The domain contains
only actual reserved operations. The constructors preserve injectivity,
so the labels used in a typed path cannot share a padded location.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open LatticeSurgery.Seam.Parallel.Register.Factory.Layout

structure Reservation (V : Type) where
  Event : Type
  place : Event ↪ V × Beat

namespace Reservation

variable {V W I : Type}

noncomputable instance finite [Fintype V] (A : Reservation V) : Fintype A.Event :=
  Fintype.ofInjective A.place A.place.injective

theorem volume [Fintype V] (A : Reservation V) :
    Fintype.card A.Event ≤ Fintype.card (V × Beat) :=
  Fintype.card_le_of_injective _ A.place.injective

def direct (V : Type) : Reservation V where
  Event := V
  place := ⟨fun v => (v, single), fun _ _ h => (Prod.mk.inj h).1⟩

def beside (A : Reservation V) (B : Reservation W) : Reservation (V ⊕ W) where
  Event := A.Event ⊕ B.Event
  place :=
    { toFun := Sum.elim (fun i => (.inl (A.place i).1, (A.place i).2))
        (fun j => (.inr (B.place j).1, (B.place j).2))
      inj' := by
        rintro (i|i) (j|j) h
        · exact congrArg Sum.inl (A.place.injective
            (Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2))
        · exact (Sum.inl_ne_inr (Prod.mk.inj h).1).elim
        · exact (Sum.inl_ne_inr (Prod.mk.inj h).1.symm).elim
        · exact congrArg Sum.inr (B.place.injective
            (Prod.ext (Sum.inr.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2)) }

def copies (A : Reservation V) (I : Type) : Reservation (I × V) where
  Event := I × A.Event
  place :=
    { toFun := fun p => ((p.1, (A.place p.2).1), (A.place p.2).2)
      inj' := by
        rintro ⟨i, a⟩ ⟨j, b⟩ h
        obtain ⟨d, e⟩ := Prod.mk.inj h
        obtain ⟨rfl, f⟩ := Prod.mk.inj d
        exact congrArg (Prod.mk i) (A.place.injective (Prod.ext f e)) }

def family {Y : I → Type} (A : (i : I) → Reservation (Y i)) :
    Reservation (Σ i, Y i) where
  Event := Σ i, (A i).Event
  place :=
    { toFun := fun p => (⟨p.1, ((A p.1).place p.2).1⟩, ((A p.1).place p.2).2)
      inj' := by
        rintro ⟨i, a⟩ ⟨j, b⟩ h
        obtain ⟨d, e⟩ := Prod.mk.inj h
        obtain ⟨rfl, f⟩ := Sigma.mk.inj d
        have hab : a = b := (A i).place.injective (Prod.ext (eq_of_heq f) e)
        exact congrArg (fun u => (⟨i, u⟩ : Σ j, (A j).Event)) hab }

def series {P Z X : Type} [Fintype P] [Fintype Z] [Fintype X]
    [DecidableEq P] [DecidableEq Z] [DecidableEq X] (R : Round P Z X) (T : ℕ) :
    Reservation (Frames P X Z T) :=
  ⟨R.Events T, R.embed T⟩

end Reservation

end LatticeSurgery.Seam.Parallel.Memory.Extraction
