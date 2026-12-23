/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Field
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Environment

/-!
# Effective Stinespring dilation for a fixed Kraus presentation
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.Program

noncomputable section

open FinitePrecision FinitePrecision.BitTime

variable {Q : Ports} {G : Alphabet Q} {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {L : Layout Q X} {M : Layout Q (Y × Z)} {N : Layout Q Y}

def PolyKraus (T : KrausFamily X Y) := ∀ i, PolyEntries (T.op i)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem AlgebraicKraus.poly {T : KrausFamily X Y} (h : AlgebraicKraus T) : PolyKraus T :=
  fun i => (h i).polynomial

theorem poly_environment (P : Program G L M) (R : Program G M N)
    {A : Matrix (Y × Z) X ℂ} (ha : Aᴴ * A = 1)
    (hp : P.channel.map = (KrausFamily.single A).map)
    (hr : R.channel.map = (KrausFamily.traceRight Y Z).map)
    (T : KrausFamily X Y) (ht : T.IsTP) (ea : PolyEntries A)
    (et : PolyKraus T) (j : T.Index ↪ Z) :
    ∃ U : Matrix.unitaryGroup (Y × Z) ℂ, PolyEntries U.val ∧ realizes P R U = T.map :=
  field_environment polyField_star P R ha hp hr T ht ea et j

end

end FTQCLean.AharonovBenOr.LevelReduction.Program
