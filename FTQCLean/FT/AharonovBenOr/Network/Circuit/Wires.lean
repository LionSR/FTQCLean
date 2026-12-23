/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.SupportedChannel

/-!
# Typed ports and products for the level reduction

A wire carries one letter of a fixed finite alphabet. A parallel
interface is a disjoint sum of wire names. A physical block replaces
one wire by a product of wire names. Bijections only regroup or
rename the same wires.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section


structure Ports where
  Carrier : Type
  [finite : Fintype Carrier]
  [decidable : DecidableEq Carrier]

attribute [instance] Ports.finite Ports.decidable

instance : CoeSort Ports Type := ⟨Ports.Carrier⟩

def Ports.of (T : Type) [Fintype T] [DecidableEq T] : Ports := ⟨T⟩

def side (A B : Ports) : Ports := .of (A ⊕ B)
def grid (A B : Ports) : Ports := .of (A × B)
def words (A Q : Ports) : Ports := .of (A → Q)

abbrev Wire (A Q : Ports) := A → Q
abbrev Mat (A B : Ports) := Matrix A B ℂ
abbrev Act (Q B A : Ports) := Matrix (Wire B Q) (Wire A Q) ℂ
abbrev Space (Q B A : Ports) := Submodule ℂ (Act Q B A)
abbrev Device (Q A B : Ports) := KrausFamily (Wire A Q) (Wire B Q)

variable {A B C D E F Q X Y Z : Ports}

def split (A B Q : Ports) : Wire (side A B) Q ≃ (Wire A Q × Wire B Q) where
  toFun w := (fun i => w (.inl i), fun j => w (.inr j))
  invFun v := Sum.elim v.1 v.2
  left_inv _ := by funext i; cases i <;> rfl
  right_inv _ := rfl

def collect (A S Q : Ports) : Wire (grid A S) Q ≃ Wire A (words S Q) where
  toFun w i j := w (i, j)
  invFun v x := v x.1 x.2
  left_inv _ := rfl
  right_inv _ := rfl

def move (Q : Ports) (e : B ≃ A) : Wire B Q ≃ Wire A Q where
  toFun w i := w (e.symm i)
  invFun v j := v (e j)
  left_inv _ := by funext; simp
  right_inv _ := by funext; simp

/-- Lift a family of wire operators, allowing a change of alphabet. -/
def bank (L : A → Mat Q X) : Matrix (Wire A Q) (Wire A X) ℂ := Matrix.piKron L

theorem bank_mul (L : A → Mat Q X) (R : A → Mat X Y) :
    bank L * bank R = bank (fun i => L i * R i) :=
  Matrix.piKron_mul L R

theorem bank_one : bank (fun _ : A => (1 : Mat Q Q)) = 1 :=
  Matrix.piKron_one

theorem bank_scalar (c : A → ℂ) :
    bank (fun i => c i • (1 : Mat Q Q)) = (∏ i, c i) • (1 : Act Q A A) := by
  conv_rhs => rw [← bank_one]
  ext
  simp only [bank, Matrix.piKron_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib]

/-- A tensor product in the actual disjoint-sum wire basis. -/
def beside (T : Matrix (Wire B Q) (Wire A X) ℂ)
    (U : Matrix (Wire D Q) (Wire C X) ℂ) :
    Matrix (Wire (side B D) Q) (Wire (side A C) X) ℂ :=
  (T ⊗ₖ U).submatrix (split B D Q) (split A C X)

theorem beside_mul (T : Matrix (Wire B Q) (Wire A X) ℂ)
    (U : Matrix (Wire D Q) (Wire C X) ℂ) (V : Matrix (Wire A X) (Wire E Y) ℂ)
    (W : Matrix (Wire C X) (Wire F Y) ℂ) :
    beside T U * beside V W = beside (T * V) (U * W) := by
  rw [beside, beside, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]
  rfl

theorem bank_side (L : side A B → Mat Q X) :
    bank L = beside (bank (fun i : A => L (.inl i))) (bank (fun j : B => L (.inr j))) := by
  ext x y
  exact Fintype.prod_sum_type (fun i : A ⊕ B => L i (x i) (y i))

theorem beside_bank (L : A → Mat Q X) (R : B → Mat Q X) :
    beside (bank L) (bank R) = bank (A := side A B) (Sum.elim L R) :=
  (bank_side (A := A) (B := B) (Sum.elim L R)).symm

def rename (e : D ≃ B) (d : C ≃ A) (T : Matrix (Wire B Q) (Wire A X) ℂ) :
    Matrix (Wire D Q) (Wire C X) ℂ :=
  T.submatrix (move Q e) (move X d)

theorem rename_mul (e : D ≃ B) (d : C ≃ A) (g : F ≃ E)
    (T : Matrix (Wire B Q) (Wire A X) ℂ) (U : Matrix (Wire A X) (Wire E Y) ℂ) :
    rename e d T * rename d g U = rename e g (T * U) :=
  Matrix.submatrix_mul_equiv _ _ _ _ _

theorem rename_bank (e : B ≃ A) (L : A → Mat Q X) :
    rename e e (bank L) = bank (fun i => L (e i)) := by
  ext x y
  rw [rename, Matrix.submatrix_apply, bank, Matrix.piKron_apply, ← Equiv.prod_comp e]
  simp only [move, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  rfl

end

end FTQCLean.AharonovBenOr.LevelReduction
