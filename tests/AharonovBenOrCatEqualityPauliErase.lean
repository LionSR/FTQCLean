/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.EqualityPauliErase

/-! # Exact raw-record overlap regressions -/

namespace FTQCLean.AharonovBenOr.Cat.Equality

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private def testEdges (_ : Fin 1) : Fin 2 × Fin 2 := (0, 1)
private def outputCat : Candidate (Fin 2) 3 := fun i => if i = 0 then 1 else 2
private def clean : Error (Fin 2) (Fin 1) 3 := 1
private def scratchShift : Error (Fin 2) (Fin 1) 3 := GenPauli.X (.inr 0)
private def catAndScratchShift : Error (Fin 2) (Fin 1) 3 :=
  GenPauli.X (.inl 1) * scratchShift

example : predictedTape 3 testEdges clean outputCat 0 = 1 := by decide
example : predictedTape 3 testEdges scratchShift outputCat 0 = 2 := by decide
example : predictedTape 3 testEdges catAndScratchShift outputCat 0 = 1 := by decide
example : readCatSource 3 catAndScratchShift outputCat 1 = 1 := by decide
example : readCatSource 3 clean outputCat 1 ≠ readCatSource 3 catAndScratchShift outputCat 1 := by
  decide

end FTQCLean.AharonovBenOr.Cat.Equality
