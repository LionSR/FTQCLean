/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Symbols

/-!
# Data flow of certified classical symbols in a fixed marked circuit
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

abbrev Circuit (x : Q) (J : Type) (A B : Ports) := Net (alphabet x) J A B

def pass (h : J → Bool) : {A B : Ports} → Circuit x J A B → (A → Prop) → B → Prop
  | _, _, .gate j g, p, _ => h j = false ∧ Op.need g p
  | _, _, .thenDo u v, p, i => pass h v (pass h u p) i
  | _, _, .both u v, p, i => Sum.elim (pass h u (p ∘ Sum.inl)) (pass h v (p ∘ Sum.inr)) i
  | _, _, .wires u i o, p, j => pass h u (p ∘ i.symm) (o j)

theorem pass_gate (h : J → Bool) (j : J) (g : Op) (p : g.take → Prop) (i : g.give) :
    pass h (Net.gate (G := alphabet x) j g) p i ↔ (h j = false ∧ g.need p) := Iff.rfl

theorem pass_index (h : I → Bool) (f : J → I) (u : Circuit x J A B) (p : A → Prop) :
    pass h (u.index f) p = pass (h ∘ f) u p := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv =>
    change pass h (v.index f) (pass h (u.index f) p) = pass (h ∘ f) v (pass (h ∘ f) u p)
    rw [hu, hv]
  | both u v hu hv =>
    ext i
    cases i <;> simp only [Net.index, pass, Sum.elim_inl, Sum.elim_inr, hu, hv]
  | wires u i o hu => exact congrArg (fun z => z ∘ o) (hu (p ∘ i.symm))

theorem pass_mono (h : J → Bool) (u : Circuit x J A B)
    {p q : A → Prop} (hp : ∀ i, p i → q i) (j : B) : pass h u p j → pass h u q j := by
  induction u with
  | gate z g =>
    rintro ⟨h₁, h₂⟩
    refine ⟨h₁, ?_⟩
    change Op at g
    cases g with
    | vote => exact Except.weaken h₂ hp le_rfl
    | copy | rest => exact hp () h₂
  | thenDo u v hu hv => exact hv (hu hp) _
  | both u v hu hv =>
    rcases j with j | j
    · exact hu (fun i => hp (.inl i)) j
    exact hv (fun i => hp (.inr i)) j
  | wires u i o hu => exact hu (fun b => hp (i.symm b)) (o j)

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
