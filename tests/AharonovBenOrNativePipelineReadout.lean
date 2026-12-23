/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.NativePipelineReadout

/-! The terminal response is indexed in the output SUM frame. -/

open FTQCLean.AharonovBenOr FTQCLean.AharonovBenOr.TwoBlockSumBoundary

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def nodes (i : Fin 7) : ZMod 11 := (i.val + 1 : ℕ)

private theorem nodes_inj : Function.Injective nodes := by decide
private theorem nodes_nz : ∀ i, nodes i ≠ 0 := by decide

/-- An output label (3,8) must use the input fibre (3,5).
Using the output fibre as the actual input would advance the target
label a second time and must give zero amplitude here. -/
example :
    preSUMCode nodes nodes_nz 2 (wireWords (fun _ => 3) (fun _ => 5)) (3, 8) ≠ 0 ∧
    preSUMCode nodes nodes_nz 2 (wireWords (fun _ => 3) (fun _ => 8)) (3, 8) = 0 := by
  let c := polynomialSampleScale nodes nodes_nz 2
  have hc : c ≠ 0 := polynomialSampleScale_ne_zero nodes nodes_nz 2
  have hd : 2 < Fintype.card (Fin 7) := by decide
  have hsub : (8 : ZMod 11) - 3 = 5 := by decide
  have hne : (8 : ZMod 11) ≠ 5 := by decide
  simp only [preSUMCode, readoutCode, wireWords_none, wireWords_some, hsub,
    polynomialLabelKet_constant nodes nodes_inj nodes_nz hd, eq_self, ite_true, hne,
    ite_false, mul_zero, and_true]
  exact mul_ne_zero hc hc
