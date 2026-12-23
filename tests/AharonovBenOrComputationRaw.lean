/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Threshold

/-!
# Raw qudit hardware, independent panel addresses and malformed files
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

-- A corrupted prefix can be lost when parsing on the empty stack.
private def junk (g : G.Symbol) : List (Token G.Symbol) :=
  [.inl g, .inr (3, [], []), .inl g]

example (g : G.Symbol) : (junk (G := G) g).foldl Wiring.next [] = [Wiring.gate g] := rfl

example (g : G.Symbol) : ¬ (Wiring.gate (G := G) g).Parses (junk (G := G) g) := by
  intro h
  have hc := h.count_eq
  exact (by decide : (2 : ℕ) ≠ 1) hc

-- Two digits of the very same source register cannot share an address.
example [Nonempty X] {i j : X} (h : i ≠ j) (r : ℕ) :
    portAt X (r * Fintype.card X + position X i) ≠
    portAt X (r * Fintype.card X + position X j) := by
  rw [portAt_pos, portAt_pos]
  exact h

open TwoBlockSumBoundary.PolynomialFrame.Thirteen

#check raw_machine
#check raw_scheduled
#check raw_deployment
#check QuditFile.bounds
#check QuditFile.unique
#check QuditFile.every
#check theorem14_qudit_polytime
#check theorem14_qudit_file

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
