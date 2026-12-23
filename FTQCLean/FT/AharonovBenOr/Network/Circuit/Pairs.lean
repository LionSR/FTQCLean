/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Comparison

/-!
# Two-wire gates and their logical bases

The circuit uses functions on labelled ports. The physical SUM
proof uses a pair of logical values and two packed physical words.
Here are the exact changes of basis, with the control first.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

abbrev two : Ports := Ports.of (Option Unit)
abbrev one : Ports := Ports.of Unit

def doublet {T : Type} (x y : T) : two → T
  | none => x
  | some _ => y

def twoBasis (Q : Ports) : Wire two Q ≃ (Q × Q) where
  toFun x := (x none, x (some ()))
  invFun x := doublet x.1 x.2
  left_inv _ := by funext j; cases j <;> rfl
  right_inv _ := rfl

def oneBasis (Q : Ports) : Wire one Q ≃ Q where
  toFun x := x ()
  invFun x _ := x
  left_inv _ := rfl
  right_inv _ := rfl

theorem allows_pair {T : Type} {P : T → Prop} {x y : T} (hx : P x) (hy : P y) :
    Allows P (Clean two) (doublet x y) := by
  rintro (_ | _)
  · exact fun _ => hx
  exact fun _ => hy

theorem two_bank (L R : Mat Q X) :
    bank (A := two) (doublet L R) =
      (L ⊗ₖ R).submatrix (twoBasis Q) (twoBasis X) := by
  ext x y
  change (∏ i : Option Unit, doublet L R i (x i) (y i)) = _
  rw [Fintype.prod_option, Fintype.prod_unique]
  rfl

theorem one_bank (L : Mat Q X) :
    bank (A := one) (fun _ => L) = L.submatrix (oneBasis Q) (oneBasis X) := by
  ext x y
  change (∏ i : Unit, L (x i) (y i)) = _
  rw [Fintype.prod_unique]
  rfl

end

end FTQCLean.AharonovBenOr.LevelReduction
