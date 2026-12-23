/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Bundle

/-!
# Original source addresses at the packed physical boundary
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

open CircuitCode FinitePrecision.BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Press

/-- All input digits of every relay come from one raw hardware
letter. Their first gates select the digit needed by the relay. -/
theorem raw_digits [Nonempty X] [Nonempty E]
    {p : A → ℕ} {a : C → ℕ} {j : C → grid A X}
    (h : Raw (grid A X) C (CircuitCode.blocksOf X p) j a n) :
    Raw A (grid C E) p (Transit.pins E j) (CircuitCode.blocksOf E a)
      (Fintype.card E * n * Fintype.card X) := by
  refine ⟨Nat.mul_pos (Nat.mul_pos Fintype.card_pos h.positive) Fintype.card_pos, ?_, ?_⟩
  · rw [grid_card, h.width, grid_card]
    ring
  intro i
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  change ((a i.1 * Fintype.card E + position E i.2) / _ / _) / _ = _
  rw [(split_digit (hj := (natural_order E).lt i.2)).1, h.rank]
  exact (split_digit (hj := (natural_order X).lt (j i.1).2)).1

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
