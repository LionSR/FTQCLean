/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Unitary

/-!
# From the numeric compiler to a printer for all algebraic unitaries
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open Program

variable {X : Type} [Fintype X] [DecidableEq X] {L : Layout Q X}
    {S : Set (Matrix.unitaryGroup X ℂ)}

def Unitaries (G : Alphabet Q) (L : Layout Q X) :=
  ∀ U : Matrix.unitaryGroup X ℂ, Algebraic U.val →
    Generates G L L (KrausFamily.single U.val).map

theorem print_unitaries [Nonempty X] (B : Builder G L S w) (hw : 0 < w)
    (hs : AlgebraicSet S) : Unitaries G L :=
  fun U hu => print_poly_unitaries B hw hs.poly U hu.polynomial

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
