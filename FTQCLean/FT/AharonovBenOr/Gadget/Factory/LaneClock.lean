/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.AddressedLaneClock
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ElementaryReplacement

/-! # The addressed lane clock for the private arithmetic compiler -/

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryLaneClock

open ElementaryReplacement (coordinates)
open AddressedFaultSupport (eval)

variable {I S : Type} [Fintype I]
variable (p : ℕ)

local notation "Spec" => FeedbackGate S p
local notation "Lane" => S → ZMod p
local notation "Bank" => I → S → ZMod p

variable (gates : List (FeedbackGate S p))

noncomputable abbrev schedule : List (I × Spec) :=
  AddressedLaneClock.schedule gates

theorem schedule_labels {T : Type} (label : I → Spec → T) :
    (schedule p gates).map (fun x => label x.1 x.2) =
      (coordinates I).flatMap (fun j => gates.map (label j)) :=
  AddressedLaneClock.schedule_labels gates label

structure Tick where
  lane : Fin (coordinates I).length
  gate : Fin gates.length

private def Tick.toAddressed (t : Tick (I := I) p gates) :
    AddressedLaneClock.Tick (I := I) gates := ⟨t.lane, t.gate⟩

noncomputable abbrev Tick.activeLane (t : Tick (I := I) p gates) : I :=
  (t.toAddressed p gates).activeLane gates

noncomputable abbrev Tick.activeGate (t : Tick (I := I) p gates) : Spec :=
  (t.toAddressed p gates).activeGate gates

noncomputable abbrev Tick.before (t : Tick (I := I) p gates) : List (I × Spec) :=
  (t.toAddressed p gates).before gates

noncomputable abbrev Tick.after (t : Tick (I := I) p gates) : List (I × Spec) :=
  (t.toAddressed p gates).after gates

theorem Tick.before_snoc (t : Tick (I := I) p gates) :
    t.before p gates =
      (((coordinates I).take t.lane.val).flatMap (fun j => gates.map (j, ·)) ++
        (gates.take t.gate.val).map (t.activeLane p gates, ·)) ++
        [(t.activeLane p gates, t.activeGate p gates)] :=
  (t.toAddressed p gates).before_snoc gates

theorem Tick.split (t : Tick (I := I) p gates) :
    t.before p gates ++ t.after p gates = schedule p gates :=
  (t.toAddressed p gates).split gates

variable [DecidableEq I]

abbrev project (j : I) (gs : List (I × Spec)) : List Spec :=
  AddressedLaneClock.project j gs

theorem project_schedule (j : I) : project p j (schedule p gates) = gates :=
  AddressedLaneClock.project_schedule gates j

variable [Fintype S] [DecidableEq S] [Fact p.Prime]

noncomputable abbrev onLane (j : I) (A : Matrix Lane Lane ℂ) : Matrix Bank Bank ℂ :=
  AddressedLaneClock.onLane p j A

noncomputable abbrev idealBank : Matrix Bank Bank ℂ :=
  AddressedLaneClock.idealBank (gates := gates) (p := p) FeedbackGate.addressed

noncomputable abbrev bankWithLane (j : I) (M : Matrix Lane Lane ℂ) : Matrix Bank Bank ℂ :=
  AddressedLaneClock.bankWithLane (gates := gates) (p := p) FeedbackGate.addressed j M

noncomputable abbrev run (gs : List (I × Spec)) : Matrix Bank Bank ℂ :=
  AddressedLaneClock.run p FeedbackGate.addressed gs

theorem run_eq_lanes (gs : List (I × Spec)) :
    run p gs = Matrix.piKronecker fun j => eval ((project p j gs).map FeedbackGate.addressed) :=
  AddressedLaneClock.run_eq_lanes p FeedbackGate.addressed gs

theorem run_schedule : run p (schedule (I := I) p gates) = idealBank (I := I) p gates :=
  AddressedLaneClock.run_schedule gates p FeedbackGate.addressed

theorem Tick.ideal (t : Tick (I := I) p gates) :
    run p (t.after p gates) * run p (t.before p gates) = idealBank (I := I) p gates :=
  AddressedLaneClock.Tick.ideal gates p FeedbackGate.addressed (t.toAddressed p gates)

structure Slot where
  tick : Tick (I := I) p gates
  lane : I
  wire : S
  idle : lane ≠ tick.activeLane p gates ∨ wire ∉ (tick.activeGate p gates).ports

private def Slot.toAddressed (z : Slot (I := I) p gates) :
    AddressedLaneClock.Slot (I := I) gates p FeedbackGate.addressed :=
  ⟨z.tick.toAddressed p gates, z.lane, z.wire, z.idle⟩

noncomputable abbrev Slot.run (z : Slot (I := I) p gates) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    Matrix Bank Bank ℂ :=
  AddressedLaneClock.Slot.run gates p FeedbackGate.addressed (z.toAddressed p gates) K

theorem Slot.run_one (z : Slot (I := I) p gates) :
    z.run p gates 1 = idealBank (I := I) p gates :=
  AddressedLaneClock.Slot.run_one gates p FeedbackGate.addressed (z.toAddressed p gates)

theorem Slot.resolve (z : Slot (I := I) p gates) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (htouch : ∃ g ∈ gates, z.wire ∈ g.addressed.ports) :
    ∃ f : AddressedIdle.Replacement FeedbackGate.addressed gates,
      z.run p gates K = bankWithLane p gates z.lane f.run :=
  AddressedLaneClock.Slot.resolve gates p FeedbackGate.addressed (z.toAddressed p gates) K htouch

end FTQCLean.AharonovBenOr.FactoryLaneClock
