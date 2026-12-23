/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.CutCalculus

/-!
# One idle among fresh raw or private-workspace allocations

A wire already present in the allocated prefix is a real one-dit port.
The blank-completion identity factors its matrix through the full
bank. The same allocation isometry works for every Kraus label.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.FactoryMass

open AddressedFaultSupport (eval eval_unitary)
open RepeatedExtraction (faultColumns addressedExtraction)
open FactoryWorkspaceClock (laneInput)
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

noncomputable section

variable {J : Type} [Fintype J] {I : Type} [Fintype I] [DecidableEq I]
  {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]

local notation "D" => ZMod p
local notation "DitOp" => Matrix D D ℂ

theorem MatrixTP.copyAllocation {vs : List (B × I)} (s : FactoryCopyAllocationClock.Slot vs)
    {M : J → DitOp} (h : MatrixTP M) :
    MatrixTP (fun j => FactoryCopyAllocationClock.Slot.columns p s (M j)) := by
  refine ((h.put s.site).copy [] vs).congr ?_
  intro j
  ext y x
  rw [FactoryCopyAllocationClock.Slot.columns, BankAllocationClock.columns_apply]
  simp only [faultColumns, Matrix.of_apply, show addressedExtraction (p := p)
    ([] : List (B × I)) = [] from rfl, eval, Matrix.mul_one]
  rfl

local notation "Sites" => PrivateRejectionFlags.CompilerSite B p
local notation "Lane" => Sites → D
local notation "Raw" => B → D

local instance workspaceLaneDec : DecidableEq Lane := inferInstance
local instance workspaceLaneFin : Fintype Lane := inferInstance
local instance workspaceRawDec : DecidableEq Raw := inferInstance
local instance workspaceRawFin : Fintype Raw := inferInstance
local instance workspaceBankDec : DecidableEq (I → Lane) := inferInstance
local instance workspaceBankFin : Fintype (I → Lane) := inferInstance

def blankLanes : (I → Raw) ↪ (I → Lane) where
  toFun x l := laneInput p (x l)
  inj' _ _ h := funext (fun l => (laneInput p).injective (congrFun h l))

theorem MatrixTP.bankAllocation (s : FactoryWorkspaceClock.Slot p I B)
    (gs : List (FeedbackGate Sites p)) {M : J → DitOp} (h : MatrixTP M) :
    MatrixTP (fun j => s.bankColumns p gs (M j)) := by
  let U := eval (gs.map FeedbackGate.addressed)
  have hu : U ∈ Matrix.unitaryGroup Lane ℂ := eval_unitary _
  have hx := (h.put s.site.2).follow (Matrix.mem_unitaryGroup_iff'.mp hu)
  have hb := hx.lane s.site.1 (fun _ => U) (fun _ => hu)
  refine (hb.start (Matrix.basisInclusion_isIsometry (blankLanes (I := I) (B := B) p))).congr ?_
  intro j
  ext y x
  rw [Matrix.mul_basisInclusion_apply]
  simp only [FactoryWorkspaceClock.Slot.bankColumns, Matrix.piKronecker_apply]
  apply Finset.prod_congr rfl
  intro i _
  by_cases he : i = s.site.1
  · subst i
    simp only [ite_true]
    rw [BankAllocationClock.columns_apply]
    rfl
  · simp only [he, ite_false, Matrix.mul_basisInclusion_apply]
    rfl

end

end FTQCLean.AharonovBenOr.FactoryMass
