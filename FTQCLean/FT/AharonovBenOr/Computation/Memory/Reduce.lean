/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Correct

/-!
# Removal of a full clock level on a fixed fault record
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

theorem one_level (u : Circuit x J A B) (h : J × Fin 55 → Bool)
    {p : A → Prop} {b : grid A Cell → Prop} (hb : Close p b) :
    Close (pass (Book.promote 1 h) u p) (pass h ((book x).grow u) b) := by
  induction u with
  | gate j g => exact gate_correct hb x j h
  | thenDo u v hu hv => exact hv (hu hb)
  | @both A B C D u v hu hv =>
    rintro (i | i) hi
    · exact hu (p := p ∘ Sum.inl) (b := fun z => b (.inl z.1, z.2))
        (fun j => hb (.inl j)) i hi
    exact hv (p := p ∘ Sum.inr) (b := fun z => b (.inr z.1, z.2))
      (fun j => hb (.inr j)) i hi
  | wires u i o hu =>
    exact fun j hj => hu (p := p ∘ i.symm) (b := fun z => b (i.symm z.1, z.2))
      (fun l => hb (i.symm l)) (o j) hj

theorem all_close (A : Ports) : Close (A := A) (fun _ => True) (fun _ => True) :=
  fun _ _ => Except.all fun _ => trivial

theorem voted_output (u : Circuit x J A one) (h : J × Fin 55 → Bool)
    (hh : pass (Book.promote 1 h) u (fun _ => True) ()) :
    Except 2 (fun j => pass h ((book x).grow u) (fun _ => True) ((), j)) :=
  (one_level u h (all_close A) () hh).weaken (fun _ => id) (by decide)

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
