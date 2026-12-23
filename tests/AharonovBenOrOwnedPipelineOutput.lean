/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.OwnedPipelineOutput

/-! Checks for joint physical-location counting. -/

open Finset
open FTQCLean.AharonovBenOr.TwoBlockSumBoundary

/-- One pair of shared and disjoint locations yields three distinct
marks, not four; the two-fault witness count is six on the full clock. -/
example :
    (({0, 1} : Finset (Fin 4)) ∪ {1, 2}).card = 3 ∧
    ((univ : Finset (Fin 4)).powersetCard 2).card = 6 := by
  decide

/-- With four locations and headroom four, no size-five witness exists. -/
example : ((univ : Finset (Fin 4)).powersetCard 5) = ∅ := by
  decide

#check successorColumns_card_le
#check not_terminalPipeBad_of_card_le
#check terminalPipeBadMass_le
#check ownedPipelineDraw_eq_ideal
#check ownedPipeline_traceNorm_le_native_headroom
#check ownedPipeline_physical_traceNorm_le
