/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.SelectionWaitMass

/-!
# Local completeness during allocated copies and arithmetic

For the running copy matrix we install blank targets before the
program and retain both outputs. A lane-bank slot may be on the
active lane or on any other lane.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryMass

open FTQCLean.CircuitGram FTQCLean.RecordedKraus
open RepeatedExtraction (wordBasis)
open AddressedFaultSupport (Gate eval_unitary)
open AddressedLaneClock (run run_eq_lanes)

noncomputable section

variable {J : Type} [Fintype J] {I : Type} [Fintype I] [DecidableEq I]
  {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]

local notation "D" => ZMod p
local notation "DitOp" => Matrix D D ℂ
local notation "Grid" => RepeatedExtraction.Basis I B p

theorem MatrixTP.copyIdle {vs : List (B × I)} (s : FactoryClockedIdle.CopySlot p vs)
    {M : J → DitOp} (h : MatrixTP M) :
    MatrixTP (fun j => FactoryClockedIdle.copyIdleColumns p s
      (ManyBody.placeAt (X := fun _ : RepeatedExtraction.Site I B => D) s.wire (M j))) := by
  let L : J → Matrix Grid Grid ℂ := fun j =>
    s.run (ManyBody.placeAt (X := fun _ : RepeatedExtraction.Site I B => D) s.wire (M j))
  have hl : MatrixTP L := MatrixTP.idle p s h
  have hi := hl.start (Matrix.basisInclusion_isIsometry (FactoryCopyInstrument.inputEmbedding p))
  let K := KrausFamily.mk J (fun j => L j *
    Matrix.basisInclusion (FactoryCopyInstrument.inputEmbedding p))
  have hk : (reindexOutput K (wordBasis (p := p)).symm).IsTP :=
    reindexOutput_isTP hi _
  refine MatrixTP.congr (M := fun j => (reindexOutput K (wordBasis (p := p)).symm).op j) hk ?_
  intro j
  ext y x
  change (L j * Matrix.basisInclusion (FactoryCopyInstrument.inputEmbedding p) :
    Matrix Grid (I → D) ℂ) ((wordBasis (p := p)).symm y) x = _
  rw [Matrix.mul_basisInclusion_apply]
  rfl

variable {S G : Type} [Fintype S] [DecidableEq S]

local instance laneFin : Fintype (S → D) := inferInstance
local instance laneDec : DecidableEq (S → D) := inferInstance
local instance bankFin : Fintype (I → S → D) := inferInstance
local instance bankDec : DecidableEq (I → S → D) := inferInstance

theorem laneBank_isometry (address : G → Gate (fun _ : S => ZMod p)) (gs : List (I × G)) :
    (AddressedLaneClock.run (I := I) (S := S) p address gs)ᴴ *
      AddressedLaneClock.run (I := I) (S := S) p address gs = 1 := by
  rw [run_eq_lanes]
  exact Matrix.mem_unitaryGroup_iff'.mp (Matrix.piKronecker_mem_unitaryGroup
    (fun _ => eval_unitary _))

theorem MatrixTP.laneIdle (address : G → Gate (fun _ : S => ZMod p)) {gs : List G}
    (s : AddressedLaneClock.Slot (I := I) (S := S) gs p address)
    {M : J → DitOp} (h : MatrixTP M) :
    MatrixTP (fun j => AddressedLaneClock.Slot.run (I := I) (S := S) gs p address s (M j)) := by
  have hl := (h.put s.wire).lane s.lane (fun _ => 1) (fun _ => one_mem _)
  exact (hl.follow (laneBank_isometry p address (s.tick.after gs))).start
    (laneBank_isometry p address (s.tick.before gs))


end

end FTQCLean.AharonovBenOr.FactoryMass
