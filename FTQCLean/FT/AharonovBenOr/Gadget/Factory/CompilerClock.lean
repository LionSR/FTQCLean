/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ClockedIdle
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.LaneClock

/-!
# Serial clock of the paired predicate bank

Instantiate the shared allocated-lane clock on the actual paired
predicate arithmetic. A bank-wire idle may occur while another lane
is active. The entire dirty bank remains in the recorded branch.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryCompilerClock

open ElementaryReplacement (coordinates)
open PairedReplacement (Bank Lane LaneSite laneSchedule predicateBank)
open AddressedFaultSupport (eval)

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]
variable (C D : Set (I → ZMod p))

local notation "Spec" => FeedbackGate (LaneSite I p) p

noncomputable abbrev schedule : List (I × Spec) :=
  FactoryLaneClock.schedule p (laneSchedule p C D)

theorem schedule_labels :
    (schedule p C D).map (fun x => PreparedFactory.Schedule.Step.finalPredicate x.1 x.2) =
      (coordinates I).flatMap
        (fun j => (laneSchedule p C D).map (PreparedFactory.Schedule.Step.finalPredicate j)) :=
  FactoryLaneClock.schedule_labels p (laneSchedule p C D)
    PreparedFactory.Schedule.Step.finalPredicate

structure Tick where
  lane : Fin (coordinates I).length
  gate : Fin (laneSchedule p C D).length

private def Tick.toLaneClock (t : Tick p C D) :
    FactoryLaneClock.Tick (I := I) p (laneSchedule p C D) :=
  ⟨t.lane, t.gate⟩

noncomputable abbrev Tick.activeLane (t : Tick p C D) : I :=
  FactoryLaneClock.Tick.activeLane p (laneSchedule p C D) (t.toLaneClock p C D)

noncomputable abbrev Tick.activeGate (t : Tick p C D) : Spec :=
  FactoryLaneClock.Tick.activeGate p (laneSchedule p C D) (t.toLaneClock p C D)

noncomputable abbrev Tick.before (t : Tick p C D) : List (I × Spec) :=
  FactoryLaneClock.Tick.before p (laneSchedule p C D) (t.toLaneClock p C D)

noncomputable abbrev Tick.after (t : Tick p C D) : List (I × Spec) :=
  FactoryLaneClock.Tick.after p (laneSchedule p C D) (t.toLaneClock p C D)

theorem Tick.before_snoc (t : Tick p C D) :
    t.before p C D =
      (((coordinates I).take t.lane.val).flatMap
        (fun j => (laneSchedule p C D).map (j, ·)) ++
        ((laneSchedule p C D).take t.gate.val).map (t.activeLane p C D, ·)) ++
        [(t.activeLane p C D, t.activeGate p C D)] :=
  FactoryLaneClock.Tick.before_snoc p (laneSchedule p C D) (t.toLaneClock p C D)

theorem Tick.split (t : Tick p C D) :
    t.before p C D ++ t.after p C D = schedule p C D :=
  FactoryLaneClock.Tick.split p (laneSchedule p C D) (t.toLaneClock p C D)

abbrev project (j : I) (gs : List (I × Spec)) : List Spec :=
  FactoryLaneClock.project p j gs

theorem project_schedule (j : I) : project p j (schedule p C D) = laneSchedule p C D :=
  FactoryLaneClock.project_schedule p (laneSchedule p C D) j

noncomputable abbrev onLane (j : I) (A : Matrix (Lane I p) (Lane I p) ℂ) :
    Matrix (Bank I p) (Bank I p) ℂ :=
  FactoryLaneClock.onLane p j A

noncomputable abbrev run (gs : List (I × Spec)) : Matrix (Bank I p) (Bank I p) ℂ :=
  FactoryLaneClock.run p gs

theorem run_eq_lanes (gs : List (I × Spec)) :
    run p gs = Matrix.piKronecker fun j => eval ((project p j gs).map FeedbackGate.addressed) :=
  FactoryLaneClock.run_eq_lanes p gs

theorem run_schedule : run p (schedule p C D) = predicateBank p C D :=
  FactoryLaneClock.run_schedule p (laneSchedule p C D)

theorem Tick.ideal (t : Tick p C D) :
    run p (t.after p C D) * run p (t.before p C D) = predicateBank p C D :=
  FactoryLaneClock.Tick.ideal p (laneSchedule p C D) (t.toLaneClock p C D)

structure Slot where
  tick : Tick p C D
  lane : I
  wire : LaneSite I p
  idle : lane ≠ tick.activeLane p C D ∨ wire ∉ (tick.activeGate p C D).ports

private def Slot.toLaneClock (z : Slot p C D) :
    FactoryLaneClock.Slot (I := I) p (laneSchedule p C D) :=
  ⟨z.tick.toLaneClock p C D, z.lane, z.wire, z.idle⟩

noncomputable abbrev Slot.run (z : Slot p C D) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    Matrix (Bank I p) (Bank I p) ℂ :=
  FactoryLaneClock.Slot.run p (laneSchedule p C D) (z.toLaneClock p C D) K

theorem Slot.run_one (z : Slot p C D) : z.run p C D 1 = predicateBank p C D :=
  FactoryLaneClock.Slot.run_one p (laneSchedule p C D) (z.toLaneClock p C D)

/-- The exact dirty bank is obtained by replacing one actual gate of the
affected paired lane. -/
theorem Slot.resolve (z : Slot p C D) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ f : FinalFactoryFault.PredicateCut p C D,
      z.run p C D K = FinalFactoryFault.predicateWithFault p C D z.lane f := by
  obtain ⟨r, hr⟩ := FactoryLaneClock.Slot.resolve p (laneSchedule p C D) (z.toLaneClock p C D) K
    (FeedbackCircuit.tableSchedule_touches (PairedReplacement.predicateOffset p C D) z.wire)
  exact ⟨⟨r.before, r.gate, r.after, r.cut, r.op, r.supported⟩, hr⟩

end FTQCLean.AharonovBenOr.FactoryCompilerClock
