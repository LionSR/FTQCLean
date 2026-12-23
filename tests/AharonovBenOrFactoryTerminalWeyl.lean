/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.TerminalWeylBudget

/-! # Distinct dit and phase weights at the terminal location -/

open FTQCLean.AharonovBenOr.FactoryTerminalWeylBudget

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

example : hammingNorm (ditLabel (p := 11) (0 : Fin 7) 6 2 3) = 2 := by
  decide

example : hammingNorm (Pi.single (6 : Fin 7) (7 : ZMod 11) : Fin 7 → ZMod 11) = 1 := by
  decide

example : hammingNorm (ditLabel (p := 11) (6 : Fin 7) 6 2 9) = 0 := by
  decide

open Matrix
open scoped Matrix

-- When the same data site is revisited, the shifts can cancel without
-- eliminating the commutation phase of the fault product.
example :
    (Pi.single (6 : Fin 7) (7 : ZMod 11) : Fin 7 → ZMod 11) ⬝ᵥ
      (Pi.single 6 2 : Fin 7 → ZMod 11) = 3 := by
  decide

example :
    (Pi.single (6 : Fin 7) (7 : ZMod 11) : Fin 7 → ZMod 11) ⬝ᵥ
      (Pi.single 0 2 : Fin 7 → ZMod 11) = 0 := by
  decide
