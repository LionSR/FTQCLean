/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.EqualityPauliReadout

/-! # Raw record pullback regressions -/

namespace FTQCLean.AharonovBenOr.Cat.Equality

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private def testEdges (_ : Fin 1) : Fin 2 × Fin 2 := (0, 1)
private def outputCat : Candidate (Fin 2) 3 := fun i => if i = 0 then 1 else 2
private def report : Record (Fin 1) 3 := fun _ => 0
private def fault : Error (Fin 2) (Fin 1) 3 := GenPauli.X (.inr 0)

example : preReadPacket 3 fault outputCat report (.inr 0) = 2 := by decide
example : preReadPacket 3 fault outputCat report (.inl 1) = 2 := by decide

-- A raw zero can come from populated input scratch.
example :
    before 3 testEdges {0} (preReadPacket 3 fault outputCat report) (.inr 0) = 1 := by decide

-- Clean report zero pulls back to different scratch than the faulty report zero.
example :
    before 3 testEdges {0} (preReadPacket 3 1 outputCat report) (.inr 0) = 2 := by decide

end FTQCLean.AharonovBenOr.Cat.Equality
