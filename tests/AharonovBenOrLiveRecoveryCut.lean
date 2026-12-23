/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.OwnedRecoveryChainReadout

/-! The live cut contracts output-labelled columns without measuring the reference. -/

open Finset
open FTQCLean.AharonovBenOr FTQCLean.AharonovBenOr.TwoBlockSumBoundary
open scoped BigOperators

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private abbrev Q := ZMod 11 × ZMod 11

private def nodes (i : Fin 7) : ZMod 11 := (i.val + 1 : ℕ)

private theorem nodes_nz : ∀ i, nodes i ≠ 0 := by decide

private def selectOutput (y : Bool × Q) : ℂ :=
  if y.1 ∧ y.2 = (3, 8) then 1 else 0

/-- Only the true reference slice selects the column. Its physical
input is the (3,5) fibre, not the (3,8) output fibre. -/
example (w : WordPair (Fin 7) 11) :
    contractLiveProbe selectOutput (fun y => preSUMCode nodes nodes_nz 2 y.2 y.1)
      (true, w) = readoutCode nodes nodes_nz 2 w (3, 5) ∧
    contractLiveProbe selectOutput (fun y => preSUMCode nodes nodes_nz 2 y.2 y.1)
      (false, w) = 0 := by
  have hsub : (8 : ZMod 11) - 3 = 5 := by decide
  have ht (q : Q) : selectOutput (true, q) = if q = (3, 8) then 1 else 0 := by
    simp [selectOutput]
  have hf (q : Q) : selectOutput (false, q) = 0 := by
    simp [selectOutput]
  constructor
  · simp only [contractLiveProbe, LinearMap.coe_mk, AddHom.coe_mk, ht, ite_mul, one_mul,
      zero_mul, sum_ite_eq', mem_univ, ite_true, preSUMCode, hsub]
  · simp [contractLiveProbe, hf]
