/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.NoisyCompiledDitTail

/-!
Report algebra controls for the boundary between an incoming residue and
a new extraction fault. These profiles are not asserted to come from any
particular physical fault history.
-/

private abbrev Dit := ZMod 11
private abbrev Word := Fin 7 → Dit

-- Distinct columns can require a larger radius even in a single report.
example : ¬ hammingNorm ((Pi.single (1 : Fin 7) 1 + Pi.single (2 : Fin 7) 1 : Word)) ≤ 1 := by
  decide

example : hammingNorm ((Pi.single (1 : Fin 7) 1 + Pi.single (2 : Fin 7) 1 : Word)) ≤ 2 := by
  decide

-- Two shifts in one column can cancel, rather than costing two units.
example : hammingNorm ((Pi.single (1 : Fin 7) 1 + Pi.single (1 : Fin 7) (-1) : Word)) = 0 := by
  decide
