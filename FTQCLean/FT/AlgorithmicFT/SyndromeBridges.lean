/-
Copyright (c) 2027 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Adaptive.MidCircuit

/-!
# The block syndromes of the algorithmic fault tolerance circuits

`AFT.SectorCircuit.syn` (transversal CNOT circuits, one Pauli sector) and `AFT.MidSchedule.syn`
(circuits with mid-circuit transversal measurements) both send the errors `x` on the blocks, one
row per block, to the matrix `x * checkᵀ`. This file bridges them to the canonical syndrome of a
CSS sector, `Matrix.mulVec` of the check matrix (the row of block `b` is `check *ᵥ x b`), and to
each other: they agree whenever the two circuits have the same check matrix.
-/

open Matrix

namespace AFT

variable {β ι κ Lg : Type*} [Fintype ι]

/-- The row of block `b` of the syndrome of a sector circuit is the syndrome `check *ᵥ x b` of the
errors of that block. -/
theorem SectorCircuit.syn_row (S : SectorCircuit β ι κ Lg) (x : Matrix β ι F2) (b : β) :
    S.syn x b = S.check *ᵥ x b := by
  funext j
  exact dotProduct_comm _ _

/-- The row of block `b` of the syndrome of a schedule with mid-circuit measurements is the
syndrome `check *ᵥ x b` of the errors of that block. -/
theorem MidSchedule.syn_row (S : MidSchedule β ι κ Lg) (x : Matrix β ι F2) (b : β) :
    S.syn x b = S.check *ᵥ x b := by
  funext j
  exact dotProduct_comm _ _

/-- The two block syndromes agree for circuits with the same check matrix. -/
theorem MidSchedule.syn_eq_sectorCircuit_syn (S : MidSchedule β ι κ Lg)
    (C : SectorCircuit β ι κ Lg) (h : S.check = C.check) (x : Matrix β ι F2) :
    S.syn x = C.syn x := by
  simp only [MidSchedule.syn, SectorCircuit.syn, h]

end AFT
