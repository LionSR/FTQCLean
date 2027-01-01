/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Leg

/-!
# A causal allocation of physical wires

A step extends the partial matching of continuing carriers to a
permutation of the available names. This only labels newly
available slots. A continuing carrier always keeps its physical
wire. The choice at a layer is a function of its incoming links
and the preceding allocation.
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

abbrev Edge (K r n k : ℕ) := Leg K r n k → Leg K r n k → Prop

def slice (t : ℕ) : Edge K r n k := fun a b => C.link a b ∧ instant a = t

def Matches (E : Edge K r n k) (σ : Equiv.Perm (Wire K r n)) :=
  ∀ a b, E a b → σ (place b) = place a

theorem extend (t : ℕ) : ∃ σ, Matches (C.slice t) σ := by
  let S := {p : Leg K r n k × Leg K r n k // C.slice t p.1 p.2}
  let f := fun s : S => place s.val.2
  let g := fun s : S => place s.val.1
  have hf : Function.Injective f := by
    intro a b eq
    have ht : instant a.val.2 = instant b.val.2 := by
      rw [C.next a.property.1, C.next b.property.1, a.property.2, b.property.2]
    have h := at_layer ht eq
    exact Subtype.ext (Prod.ext (C.backward a.property.1 (h.symm ▸ b.property.1)) h)
  have hg : Function.Injective g := by
    intro a b eq
    have h := at_layer (a.property.2.trans b.property.2.symm) eq
    exact Subtype.ext (Prod.ext h (C.forward a.property.1 (h.symm ▸ b.property.1)))
  let : Finite S := Finite.of_injective f hf
  obtain ⟨σ, ok⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨σ, fun a b h => ok ⟨(a, b), h⟩⟩

open scoped Classical in
noncomputable def pick (E : Edge K r n k) : Equiv.Perm (Wire K r n) :=
  if h : ∃ σ, Matches E σ then h.choose else Equiv.refl _

theorem picked (t : ℕ) : Matches (C.slice t) (pick (C.slice t)) := by
  rw [pick, dite_eq_left (C.extend t)]
  exact (C.extend t).choose_spec

noncomputable def resolve : ℕ → Equiv.Perm (Wire K r n)
  | 0 => Equiv.refl _
  | t + 1 => (pick (C.slice t)).trans (resolve t)

theorem history (D : Flow K r n k) (t : ℕ) (h : ∀ j < t, C.slice j = D.slice j) :
    C.resolve t = D.resolve t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [resolve, resolve, h t (Nat.lt_succ_self _), ih (fun j hj => h j (by omega))]

end Flow

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
