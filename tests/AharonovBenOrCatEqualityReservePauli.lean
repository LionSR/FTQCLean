/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.EqualityReservePauli

/-! # Outgoing reserve port regressions -/

namespace FTQCLean.AharonovBenOr.Cat.Equality

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private def cat : Candidate (Fin 2) 3 := fun i => if i = 0 then 1 else 2
private def deliveredFault : Error (Fin 2) (Fin 2) 3 := GenPauli.X (.inl 1)
private def unusedFault : Error (Fin 2) (Fin 2) 3 := GenPauli.X (.inr 1)

example : portSource 3 deliveredFault cat Sum.inl 1 = 1 := by decide
example : portSource 3 deliveredFault cat Sum.inr 1 = 2 := by decide
example : portSource 3 unusedFault cat Sum.inl 1 = 2 := by decide
example : portSource 3 unusedFault cat Sum.inr 1 = 1 := by decide

private def edge (_ : Fin 1) : Fin 2 × Fin 2 := (0, 1)

example : predictedTape 3 edge 1 (portSource 3 unusedFault cat Sum.inr) 0 = 0 := by decide
example : predictedTape 3 edge 1 (portSource 3 deliveredFault cat Sum.inr) 0 = 1 := by decide

end FTQCLean.AharonovBenOr.Cat.Equality
