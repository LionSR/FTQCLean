/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Switch
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Mask

/-!
# The effective operator on the candidate wires for one fixed control word
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

def choice (x : Q) (b : Wire S Q) : grid Q S ≃ grid Q S where
  toFun i := (pin x (b i.2) i.1, i.2)
  invFun i := ((pin x (b i.2)).symm i.1, i.2)
  left_inv _ := Prod.ext (Equiv.symm_apply_apply _ _) rfl
  right_inv _ := Prod.ext (Equiv.apply_symm_apply _ _) rfl

theorem choice_default (x : Q) (b : Wire S Q) (i : S) :
    choice x b (x, i) = (b i, i) := Prod.ext (pin_select _ _) rfl

/-- Input routing into one selector per column. -/
def connect (Q S : Ports) : side S (grid Q S) ≃ grid (side one Q) S where
  toFun := Sum.elim (fun i => (.inl (), i)) (fun v => (.inr v.1, v.2))
  invFun i := Sum.elim (fun _ => .inl i.2) (fun v => .inr (v, i.2)) i.1
  left_inv i := by cases i <;> rfl
  right_inv i := by rcases i with ⟨_ | _, _⟩ <;> rfl

def pickMatrix (M : Act Q (grid Q S) (grid (side one Q) S)) (c : Wire S Q) :
    Act Q (grid Q S) (grid Q S) :=
  Matrix.of fun y v => M y (move Q (connect Q S) (Sum.elim c v))

def isolate (x : Q) (b c : Wire S Q) :
    Act Q (grid Q S) (grid (side one Q) S) →ₗ[ℂ] Act Q (grid Q S) (grid Q S) where
  toFun M := rename (.refl _) (choice x b) (pickMatrix M c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem separated (x : Q) (b c : Wire S Q)
    (L : S → Act Q Q (side one Q)) :
    isolate x b c (weave L) =
      weave (fun i => rename (.refl _) (pin x (b i))
        (Matrix.of fun y w => L i y (Sum.elim (fun _ => c i) w))) := by
  ext y v
  change (∏ i : S, L i (fun j => y (j, i)) (fun j =>
    move Q (connect Q S) (Sum.elim c (move Q (choice x b) v)) (j, i))) = _
  rw [weave_entry]
  apply prod_congr rfl
  intro i _
  refine congrArg (L i (fun j => y (j, i))) ?_
  funext j
  cases j <;> rfl

theorem isolate_mask (x : Q) (b c : Wire S Q) (p : S → Bool)
    (hf : ∀ i, p i = false → c i = b i) (L : S → Act Q Q (side one Q))
    (hl : ∀ i, p i = false → L i ∈ Submodule.span ℂ (Set.range (router x).op)) :
    isolate x b c (weave L) ∈ onMask (affected Q p) Q := by
  rw [separated]
  apply weave_mask
  intro i hi
  rw [hf i hi]
  exact pure_slice x (b i) (hl i hi)

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
