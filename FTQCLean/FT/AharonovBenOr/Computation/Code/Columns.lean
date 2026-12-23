/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.BlockCut

/-!
# Regrouping the actual sites before and after a procedure
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def groupOutputs (M : Act Q (grid A S) B) : Matrix (Wire A (words S Q)) (Wire B Q) ℂ :=
  M.submatrix (collect A S Q).symm id

def flattenOutputs (M : Matrix (Wire A (words S Q)) (Wire B Q) ℂ) : Act Q (grid A S) B :=
  M.submatrix (collect A S Q) id

theorem flat_group (M : Act Q (grid A S) B) : flattenOutputs (groupOutputs M) = M := by
  ext
  simp [groupOutputs, flattenOutputs]

theorem group_mul (M : Act Q (grid A S) (grid B S)) (N : Act Q (grid B S) C) :
    groupOutputs (M * N) = blocks M * groupOutputs N :=
  (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

theorem group_right (M : Act Q (grid A S) B) (N : Act Q B C) :
    groupOutputs (M * N) = groupOutputs M * N :=
  (Matrix.submatrix_mul_equiv M N _ (Equiv.refl _) _).symm

theorem group_columns (c : Code Q S) (A : Ports) :
    groupOutputs (c.columns A) = bank (fun _ : A => outputBlock c.embed) := by
  ext
  simp [Code.columns, groupOutputs, outputBlock]

def onRow (L : grid A S → Mat Q Q) (i : A) : Mat (words S Q) (words S Q) :=
  bank (fun j : S => L (i, j))

theorem group_bank (L : grid A S → Mat Q Q) :
    blocks (bank L) = bank (onRow L) := by
  ext x y
  exact Fintype.prod_prod_type
    (fun i : A × S => L i (x i.1 i.2) (y i.1 i.2))

theorem group_error (c : Code Q S) (L : grid A S → Mat Q Q) :
    groupOutputs (bank L * c.columns A) =
      bank (fun i => onRow L i * outputBlock c.embed) := by
  rw [group_mul, group_bank, group_columns, bank_mul]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
