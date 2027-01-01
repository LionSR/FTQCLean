/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.OccurrenceMass

/-! Exact tests for tagged physical draws and repeated wait gates. -/

open Matrix FTQCLean
open scoped Matrix BigOperators
open FTQCLean.AharonovBenOr FTQCLean.AharonovBenOr.NativeKrausPattern
open FTQCLean.AharonovBenOr.RecoveryFaultSets

namespace AharonovBenOrNativeRecoveryLedgerTest

local notation "Clock" => RecoveryClock.Location Unit Unit Unit Unit

private def xOnly (i : Clock) : Bool :=
  RecoveryClock.mark (fun _ => true) (fun _ => false) (fun _ => false) (fun _ => false) i

private def zOnly (i : Clock) : Bool :=
  RecoveryClock.mark (fun _ => false) (fun _ => false) (fun _ => true) (fun _ => false) i

private def foot : Clock → RecoveryMasks (Fin 2) :=
  RecoveryClock.footprint (fun _ => {0}) (fun _ => {1}) (fun _ => {1}) (fun _ => {0})

-- The same zero list index in a different stage is a different occurrence.
example : Fintype.trueSet xOnly ∩ Fintype.trueSet zOnly = ∅ := by decide +kernel

-- Empty tail marks do not consume either tail, and both extraction tags retain their own lanes.
example :
    let m := RecoveryMasks.ofOccurrences foot (Fintype.trueSet (fun i => xOnly i || zOnly i))
    m.ditExtract = {0} ∧ m.ditTail = ∅ ∧ m.phaseExtract = {1} ∧ m.phaseTail = ∅ := by
  decide +kernel

private def firstWait : PrivateReports.Site (Fin 2) 3 := (0, .inr 0)
private def secondWait : PrivateReports.Site (Fin 2) 3 := (1, .inr 0)

private noncomputable def waitSchedule :
    List (AddressedFaultSupport.Gate (fun _ : PrivateReports.Site (Fin 2) 3 => ZMod 3)) :=
  [RecoveryFaultLocations.waitGate firstWait, RecoveryFaultLocations.waitGate firstWait,
    RecoveryFaultLocations.waitGate secondWait]

private noncomputable def waitPattern :
    NativeKrausPattern waitSchedule (fun _ => Unit) :=
  fromDraw id ({(0 : Fin 3), 1} : Finset (Fin 3)) (fun _ _ => 1)
    (fun _ _ => one_mem _) (fun _ _ => by simp)

-- The first two waits are two charged locations, though their common lane is counted once.
example : (Fintype.trueSet waitPattern.marked).card = 2 := by decide +kernel

example (u : waitPattern.Outcome) :
    (AddressedFaultSupport.faultPorts (waitPattern.steps u)).image Prod.fst = {0} := by
  rw [waitPattern.projectedFaultPorts_eq]
  decide +kernel

end AharonovBenOrNativeRecoveryLedgerTest
