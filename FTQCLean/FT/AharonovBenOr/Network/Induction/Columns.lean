/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Translation

/-!
# Column gates on flat registers

A gate at position i takes the i-th physical letter of every input
block. The two tensor factorizations below relate this view of a
transversal layer to the block coordinates at a cut.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {S T : Ports}

def columns (A S Q : Ports) : Wire (grid A S) Q ≃ (S → Wire A Q) where
  toFun x i a := x (a, i)
  invFun x j := x j.2 j.1
  left_inv _ := rfl
  right_inv _ := rfl

def weave (L : S → Act Q B A) : Act Q (grid B S) (grid A S) :=
  (Matrix.piKron L).submatrix
    (columns B S Q) (columns A S Q)

theorem weave_entry (L : S → Act Q B A) (x : Wire (grid B S) Q) (y : Wire (grid A S) Q) :
    weave L x y = ∏ i : S, L i (fun b => x (b, i)) (fun a => y (a, i)) := rfl

theorem weave_mul (L : S → Act Q C B) (R : S → Act Q B A) :
    weave L * weave R = weave (fun i => L i * R i) := by
  rw [weave, weave, Matrix.submatrix_mul_equiv, Matrix.piKron_mul]
  rfl

theorem weave_one : weave (fun _ : S => (1 : Act Q A A)) = 1 := by
  rw [weave, Matrix.piKron_one, Matrix.submatrix_one_equiv]

theorem weave_adj (L : S → Act Q B A) : (weave L)ᴴ = weave (fun i => (L i)ᴴ) := by
  rw [weave, Matrix.conjTranspose_submatrix, Matrix.piKron_conjTranspose]
  rfl

theorem weave_rows (L : S → A → Mat Q Q) :
    blocks (weave (fun i => bank (L i))) =
      bank (A := A) (Q := words S Q) (X := words S Q) (fun a => bank (fun i => L i a)) := by
  ext x y
  exact Finset.prod_comm

/-- Distribution of a sum of column sets over a fixed set of rows. -/
def across (A S T : Ports) :
    grid A (side S T) ≃ side (grid A S) (grid A T) where
  toFun := fun
    | (a, .inl i) => .inl (a, i)
    | (a, .inr i) => .inr (a, i)
  invFun := fun
    | .inl (a, i) => (a, .inl i)
    | .inr (a, i) => (a, .inr i)
  left_inv x := by rcases x with ⟨_, _ | _⟩ <;> rfl
  right_inv x := by cases x <;> rfl

def orderColumns (A : Ports) (e : T ≃ S) : grid A T ≃ grid A S :=
  (Equiv.refl A).prodCongr e

def loneColumn (A : Ports) : grid A one ≃ A :=
  ⟨Prod.fst, fun a => (a, ()), fun _ => rfl, fun _ => rfl⟩

theorem weave_side (L : S → Act Q B A) (R : T → Act Q B A) :
    weave (S := side S T) (Sum.elim L R) =
      rename (across B S T) (across A S T) (beside (weave L) (weave R)) := by
  ext x y
  exact Fintype.prod_sum_type (fun j : S ⊕ T =>
    Sum.elim L R j (fun b => x (b, j)) (fun a => y (a, j)))

theorem weave_order (e : T ≃ S) (L : S → Act Q B A) :
    weave (fun i => L (e i)) =
      rename (orderColumns B e) (orderColumns A e) (weave L) := by
  ext x y
  rw [weave_entry, rename, Matrix.submatrix_apply, weave_entry, ← Equiv.prod_comp e]
  refine prod_congr rfl fun i _ => ?_
  change _ = L (e i) (fun b => x (b, e.symm (e i))) (fun a => y (a, e.symm (e i)))
  rw [Equiv.symm_apply_apply]

theorem weave_lone (M : Act Q B A) :
    weave (fun _ : one => M) = rename (loneColumn B) (loneColumn A) M := by
  ext x y
  change (∏ i : Unit, M (fun b => x (b, i)) (fun a => y (a, i))) = _
  rw [Fintype.prod_unique]
  rfl

end

end FTQCLean.AharonovBenOr.LevelReduction
