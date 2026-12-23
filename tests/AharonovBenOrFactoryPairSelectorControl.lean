/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.PairSelectorControl
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-! # Exact two-fault budget with one charged control fault -/

namespace FTQCLean.AharonovBenOr.FactoryPairSelect.ControlTest

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private abbrev K := ZMod 11
private abbrev W := Fin 7 → K

private def nodes : W := ![1, 2, 3, 4, 5, 6, 7]

private def e (j : Bool × Bool) : W :=
  if j = (true, false) then Pi.single 4 2 else 0

private def charge (j : Bool × Bool) : ℕ := if j = (true, false) then 1 else 0

private def badRoute (_ : Fin 7) (x : Bool × Bool → K) : K :=
  x (true, false) + x (true, false)

private theorem nodes_injective : Function.Injective nodes := by
  intro i j
  revert i j
  decide

private theorem charged_weight (j : Bool × Bool) : hammingNorm (e j) ≤ charge j := by
  rcases j with ⟨i, j⟩
  cases i <;> cases j <;> decide

-- Neither report need describe its source in this charged branch.
-- The bad route duplicates the disturbed source rather than following
-- either prescribed pair; it still cannot spread the kicking component.
example : hammingNorm (fun i => badRoute i (fun j => e j i)) ≤ 1 :=
  complementary_selectKick_control nodes nodes_injective (by decide)
    (n := 2) (by decide) (by decide) e charge (control := 1) charged_weight (by decide)
    (fun _ => 5) (fun _ => 6) badRoute (fun _ => add_zero 0) (by intro h; cases h)

example : hammingNorm (fun i => badRoute i (fun j => e j i)) = 1 := by
  decide

end FTQCLean.AharonovBenOr.FactoryPairSelect.ControlTest
