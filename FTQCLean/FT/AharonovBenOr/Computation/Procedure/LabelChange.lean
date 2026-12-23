/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.Control

/-!
# Changing the logical names leaves the encoded range fixed
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Code

variable (c : Code Q S) (e : Equiv.Perm Q)

def names (e : Equiv.Perm Q) : Equiv.Perm (Wire one Q) :=
  (oneBasis Q).trans (e.trans (oneBasis Q).symm)

def reindex : Code Q S where
  longer := c.longer
  embed := c.embed.submatrix (Equiv.refl _) (names e)
  gram := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, c.gram,
      Matrix.submatrix_one_equiv]

theorem same_projector :
    (c.reindex e).embed * (c.reindex e).embedᴴ = c.embed * c.embedᴴ := by
  rw [reindex, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  rfl

theorem reindex_word (M : Act Q one one) :
    (c.reindex e).embed * M.submatrix (names e) (names e) * (c.reindex e).embedᴴ =
      c.embed * M * c.embedᴴ := by
  rw [reindex, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  rfl

def column (a : Q) : Act Q S start := c.embed * loadWord (A := one) (fun _ => a)

theorem reindex_column (a : Q) :
    (c.reindex e).column a = c.column (e a) := by
  ext i j
  rw [column, column, Entrance.mul_word, Entrance.mul_word]
  rfl

theorem same_blank {o : Q} (h : e o = o) :
    (c.reindex e).column o = c.column o := by
  rw [reindex_column, h]

end Code

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
