/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.TransversalControl
import FTQCLean.FT.AharonovBenOr.Network.Basis.Input

/-!
# Input and output matrix columns with the controls discarded
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q} {c : Code Q S}

namespace Control

variable {D : Control G} {a o : Q}

local instance emptyLoaderDomain : IsEmpty start.Carrier := ⟨fun x => Empty.elim x⟩

def entry (S : Ports) : S ≃ side S start where
  toFun := Sum.inl
  invFun := Sum.elim id Empty.elim
  left_inv _ := rfl
  right_inv x := by
    cases x with
    | inl _ => rfl
    | inr i => exact Empty.elim i

def exit (S : Ports) : S ≃ side start S where
  toFun := Sum.inr
  invFun := Sum.elim Empty.elim id
  left_inv _ := rfl
  right_inv x := by
    cases x with
    | inl i => exact Empty.elim i
    | inr _ => rfl

def sourcePair (B : Act Q S S) (P : Act Q S start) : Act Q (side S S) S :=
  rename (Equiv.refl _) (entry S) (beside B P)

def targetPair (E : Act Q start S) (F : Act Q S S) : Act Q S (side S S) :=
  rename (exit S) (Equiv.refl _) (beside E F)

theorem input_column (Y : Act Q (side S S) (side S S)) (B : Act Q S S)
    (P : Act Q S start) (x z i : Wire S Q) (w : Wire start Q) :
    (Y * sourcePair B P) ((split S S Q).symm (z, i)) x =
      (∑ y : Wire S Q, B y x • (part Y z y * P)) i w := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (split S S Q).symm, Fintype.sum_prod_type,
    Matrix.sum_apply]
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  let w' := (split S start Q (move Q (entry S) x)).2
  change part Y z y i j * (B y x * P j w') = _
  rw [Subsingleton.elim w' w]
  ring

theorem row_output (E : Act Q start S) (F : Act Q S S) (Y : Act Q (side S S) (side S S))
    (B : Act Q S S) (P : Act Q S start) (x : Wire S Q) (w : Wire start Q) :
    targetPair E F * (Y * sourcePair B P) * loadWord x =
      ∑ z : Wire S Q, E w z • (F * ∑ y : Wire S Q, B y x • (part Y z y * P)) := by
  ext i v
  rw [Entrance.mul_word, Matrix.mul_apply, ← Equiv.sum_comp (split S S Q).symm,
    Fintype.sum_prod_type, Matrix.sum_apply]
  refine sum_congr rfl fun z _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : targetPair E F i ((split S S Q).symm (z, j)) = E w z * F i j := by
    let w' := (split start S Q (move Q (exit S) i)).1
    change E w' z * F i j = _
    rw [Subsingleton.elim w' w]
  rw [he, input_column Y B P x z j v, mul_assoc]

end Control

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
