/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Program
import FTQCLean.FT.AharonovBenOr.Network.Induction.ColumnSpread

/-!
# Changing between a timed layout and a bank of code blocks

The wire cut is an equivalence throughout, including the logical
coordinates. Both arbitrary errors within a column and gates acting
across all coordinates can use this change of coordinates.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

variable [Fintype I] [DecidableEq I] {L : Layout Q X} {M : Layout Q Y}

local notation "Γi" => Ports.of I
local notation "Ωb" => words Γi Q

namespace Layout

def byColumn (I : Type) [Fintype I] [DecidableEq I] (L : Layout Q X) :
    Wire L.ports (words (Ports.of I) Q) ≃ (I → X) :=
  (collect L.ports (Ports.of I) Q).symm.trans (L.many I).unpack

def encoded (L : Layout Q X) (E : Mat Ωb Q) : Matrix (I → X) X ℂ :=
  (cleanBank E L.ports).submatrix (L.byColumn I).symm L.unpack.symm

def readGate (M : Layout Q Y) (L : Layout Q X) (V : Act Q M.ports L.ports) :
    Matrix Y X ℂ := V.submatrix M.unpack.symm L.unpack.symm

def readStage (I : Type) [Fintype I] [DecidableEq I] (M : Layout Q Y) (L : Layout Q X)
    (F : Act Q (grid M.ports (Ports.of I)) (grid L.ports (Ports.of I))) :
    Matrix (I → Y) (I → X) ℂ :=
  F.submatrix (M.many I).unpack.symm (L.many I).unpack.symm

theorem readStage_eq (F : Act Q (grid M.ports Γi) (grid L.ports Γi)) :
    readStage I M L F =
      (blocks F).submatrix (M.byColumn I).symm (L.byColumn I).symm := rfl

theorem readStage_mul [Fintype X] (F : Act Q (grid M.ports Γi) (grid L.ports Γi))
    (T : InputCols Q Γi L.ports) :
    readStage I M L F * T.submatrix (L.byColumn I).symm L.unpack.symm =
      (blocks F * T).submatrix (M.byColumn I).symm L.unpack.symm := by
  rw [readStage_eq, Matrix.submatrix_mul_equiv]

theorem encoded_mul [Fintype Y] (E : Mat Ωb Q) (V : Act Q M.ports L.ports) :
    M.encoded E * readGate M L V =
      (cleanBank E M.ports * V).submatrix (M.byColumn I).symm L.unpack.symm := by
  rw [encoded, readGate, Matrix.submatrix_mul_equiv]

theorem read_weave (D : Γi → Act Q L.ports L.ports) :
    readStage I L L (weave D) = Matrix.piKron (fun i => readGate L L (D i)) := rfl

theorem read_one [DecidableEq X] :
    readGate L L 1 = 1 := Matrix.submatrix_one_equiv _

end Layout

end

end FTQCLean.AharonovBenOr.LevelReduction
