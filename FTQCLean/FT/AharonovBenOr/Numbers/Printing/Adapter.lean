/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Printing.Source
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Digits

/-!
# The physical dimension adapter preserves the algebraic presentation

Invalid input digits use the same local reset matrices as the joint
fault argument. The proof covers every branch of the reset.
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

variable {S T : Ports}

theorem unpack_algebraic (a : Adapter Q T) (A : Ports) : AlgebraicKraus (a.unpack A) := by
  intro j x y
  rw [a.unpack_entry j]
  split
  · exact isAlgebraic_one
  exact isAlgebraic_zero

theorem Source.guard (h : Source G) (a : Adapter Q T) : Source (G.guard a) := by
  intro g
  refine ⟨(h g).1, fun i => ?_⟩
  change Algebraic ((a.pack _).op i.1 * ((G.gate g).op i.2.1 * (a.unpack _).op i.2.2))
  exact (algebraic_inclusion (a.inclusion (G.output g))).mul
    (((h g).2 _).mul (unpack_algebraic _ _ _))

theorem Source.gates [Nonempty S] (h : Source G) (a : Adapter Q (words S T)) :
    Source (a.gates G) := by
  intro g
  constructor
  · change 0 < arity (grid (G.input g) S) (grid (G.output g) S)
    rw [grid_arity]
    exact Nat.mul_pos (h g).1 Fintype.card_pos
  intro i x y
  exact ((h.guard a) g).2 i (collect (G.output g) S T x) (collect (G.input g) S T y)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
