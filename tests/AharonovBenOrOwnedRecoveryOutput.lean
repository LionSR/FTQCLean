/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.OwnedRecoveryOutput

/-! Exact tests that use the joint law rather than independent record draws. -/

open Finset FTQCLean
open scoped BigOperators

noncomputable section

private theorem unitDraws : (univ : Finset (Finset Unit)) = {∅, {()}} := by
  decide +kernel

private def halfFault (F : Finset Unit) (r : Bool) : ℝ :=
  if r = decide (() ∈ F) then 1 / 2 else 0

private def law : FaultRecordLaw Unit Bool where
  joint := halfFault
  rates _ := 1 / 2
  joint_nonneg F r := by
    unfold halfFault
    split <;> norm_num
  stochastic := by
    have hu : ∀ F : Finset Unit, F = ∅ ∨ F = {()} := by
      intro F
      have h := mem_univ F
      rw [unitDraws] at h
      simpa only [mem_insert, mem_singleton] using h
    refine ⟨?_, ?_, ?_⟩
    · intro F
      rcases hu F with h | h <;> subst F <;> norm_num [halfFault, Fintype.sum_bool]
    · rw [unitDraws]
      norm_num [halfFault, Fintype.sum_bool]
    · intro F
      rcases hu F with h | h <;> subst F <;> simp only [unitDraws]
      · norm_num [sum_filter, halfFault, Fintype.sum_bool]
      · norm_num [sum_filter, halfFault, Fintype.sum_bool]

/-- A fault and its matching record have mass 1/2, not the product
of their marginals (which would incorrectly give 1/4). -/
example : law.jointEventMass (fun F r => () ∈ F ∧ r = true) = 1 / 2 := by
  classical
  simp only [FaultRecordLaw.jointEventMass, sum_filter, unitDraws, law]
  norm_num [halfFault, Fintype.sum_bool]

/-- A fault with its mismatched external record does not occur. -/
example : law.jointEventMass (fun F r => () ∈ F ∧ r = false) = 0 := by
  classical
  simp only [FaultRecordLaw.jointEventMass, sum_filter, unitDraws, law]
  norm_num [halfFault, Fintype.sum_bool]

open scoped Classical in
/-- The good complement uses the same draw and record. -/
example : 1 - (∑ x ∈ Finset.univ.filter
    (fun x : Finset Unit × Bool => x.2 = decide (() ∈ x.1)), law.pairWeight x) = 0 := by
  classical
  rw [law.one_sub_pairWeight (fun F r => r = decide (() ∈ F))]
  simp only [FaultRecordLaw.jointEventMass, sum_filter, unitDraws, law]
  norm_num [halfFault, Fintype.sum_bool]

end
