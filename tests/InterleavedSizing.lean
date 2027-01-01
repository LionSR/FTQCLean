/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Apm.ZhaoTower

/-! Integer resource checks for repeated use of the Zhao Table A1 code. -/

open ApmZhaoTableA1.Tower

example : Fintype.card (Sites 2) = 1327104 ∧
    (code 2).toStabCode.numLogical = 336400 ∧ (code 2).toStabCode.distance = 144 := by
  rw [card, logical, distance]
  norm_num

example : (code 2).toStabCode.DistGE (2 * 71 + 1) ∧ ¬ (code 2).toStabCode.DistGE (2 * 72 + 1) := by
  rw [depth, depth]
  decide +kernel

-- Even one request above capacity incurs a full second block.
example : budget 144 336400 = 1327104 ∧ budget 144 336401 = 2654208 := by
  decide +kernel

-- At the same batch size the jump from 12 to 13 distance can be costly.
example : budget 12 580 = 1152 ∧ budget 13 580 = 1327104 := by decide +kernel

example : budget 144 1000000 = 3981312 := by decide +kernel

example {κ : Type} [Fintype κ] (d : κ → ℕ)
    (hd : ∀ j, (code (d j)).toStabCode.DistGE 144)
    (hc : 1000000 ≤ ∑ j, (code (d j)).toStabCode.numLogical) :
    3981312 ≤ ∑ j, Fintype.card (Sites (d j)) := by
  rw [← show budget 144 1000000 = 3981312 by decide +kernel]
  exact minimal d hd hc

example : 0.276 < exponent ∧ exponent < 0.277 := by
  have h := exponent_bounds
  norm_num at h ⊢
  exact h
