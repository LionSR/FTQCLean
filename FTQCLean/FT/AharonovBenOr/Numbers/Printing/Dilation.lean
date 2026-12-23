/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Output

/-!
# Printing unitary dilations with their initial and final operations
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

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {L : Layout Q X} {M : Layout Q (Y × Z)} {N : Layout Q Y}

theorem Unitaries.dilate (h : Unitaries G M) (P : Program G L M) (R : Program G M N)
    {A : Matrix (Y × Z) X ℂ} (ha : Aᴴ * A = 1)
    (hp : P.channel.map = (KrausFamily.single A).map)
    (hr : R.channel.map = (KrausFamily.traceRight Y Z).map)
    (T : KrausFamily X Y) (ht : T.IsTP) (ea : Algebraic A)
    (et : AlgebraicKraus T) (j : T.Index ↪ Z) : Generates G L N T.map := by
  obtain ⟨U, hu, he⟩ := algebraic_environment P R ha hp hr T ht ea et j
  rw [← he]
  exact Generates.frame P R (h U hu)

omit [Fintype X] [DecidableEq X] in
theorem Unitaries.shrink (h : Unitaries G M) (P : Program G N M) (R : Program G M N)
    {A : Matrix (Y × Z) Y ℂ} (ha : Aᴴ * A = 1)
    (hp : P.channel.map = (KrausFamily.single A).map)
    (hr : R.channel.map = (KrausFamily.traceRight Y Z).map)
    (ea : Algebraic A) (z : Z) : Unitaries G N := by
  intro V hv
  exact h.dilate P R ha hp hr (KrausFamily.single V.val)
    (KrausFamily.isUnitary_single V.property).isTP ea (fun _ => hv)
    ⟨fun _ => z, fun _ _ _ => @Subsingleton.elim Unit _ _ _⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
