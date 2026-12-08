/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactoryClockedIdle

/-!
# Serial clock of the paired predicate bank

Each tick runs one actual addressed gate of one private compiler lane.
The other allocated bank wires are idle. A bank-wire idle can occur
while any lane is active, including before the idle wire's lane has
started or after it has finished. The entire dirty bank is retained.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactoryCompilerClock

open ElementaryReplacement (coordinates)
open PairedReplacement (Bank Lane LaneSite laneSchedule predicateBank)
open AddressedFaultSupport (eval eval_append)

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Spec" => FeedbackGate (LaneSite I p) p

variable (C D : Set (I → ZMod p))

private def inLane (j : I) (gs : List Spec) : List (I × Spec) :=
  gs.map (j, ·)

/-- The lane order is the `coordinates` traversal in `nativeSchedule`.
Every lane uses the literal polynomial arithmetic compiler. -/
noncomputable def schedule : List (I × Spec) :=
  (coordinates I).flatMap fun j => inLane p j (laneSchedule p C D)

/-- The addressed compiler ticks are the final-predicate segment of
the native factory's location list, in its declared serial order. -/
theorem schedule_labels :
    (schedule p C D).map (fun x => PreparedFactory.Schedule.Step.finalPredicate x.1 x.2) =
      (coordinates I).flatMap
        (fun j => (laneSchedule p C D).map (PreparedFactory.Schedule.Step.finalPredicate j)) := by
  simp [schedule, inLane, List.map_flatMap, List.map_map, Function.comp_def]

/-- A serial tick has a unique lane-list index and a unique occurrence
in that lane's addressed list, even when gate specifications coincide. -/
structure Tick where
  lane : Fin (coordinates I).length
  gate : Fin (laneSchedule p C D).length

noncomputable def Tick.activeLane (t : Tick p C D) : I :=
  (coordinates I)[t.lane.val]

noncomputable def Tick.activeGate (t : Tick p C D) : Spec :=
  (laneSchedule p C D)[t.gate.val]

/-- The clock puts the active gate before the disjoint idle slots. -/
noncomputable def Tick.before (t : Tick p C D) : List (I × Spec) :=
  ((coordinates I).take t.lane.val).flatMap (fun j => inLane p j (laneSchedule p C D)) ++
    inLane p (t.activeLane p C D) ((laneSchedule p C D).take (t.gate.val + 1))

noncomputable def Tick.after (t : Tick p C D) : List (I × Spec) :=
  inLane p (t.activeLane p C D) ((laneSchedule p C D).drop (t.gate.val + 1)) ++
    ((coordinates I).drop (t.lane.val + 1)).flatMap (fun j => inLane p j (laneSchedule p C D))

/-- The named gate is the final active operation before the idle,
also when equal gate specifications occur elsewhere in the list. -/
theorem Tick.before_snoc (t : Tick p C D) :
    t.before p C D =
      (((coordinates I).take t.lane.val).flatMap (fun j => inLane p j (laneSchedule p C D)) ++
        inLane p (t.activeLane p C D) ((laneSchedule p C D).take t.gate.val)) ++
        [(t.activeLane p C D, t.activeGate p C D)] := by
  unfold Tick.before
  rw [List.take_succ_eq_append_getElem t.gate.isLt]
  simp only [inLane, List.map_append, List.map_cons, List.map_nil, Tick.activeGate,
    List.append_assoc]

theorem Tick.split (t : Tick p C D) :
    t.before p C D ++ t.after p C D = schedule p C D := by
  have hc := List.take_append_drop (t.lane.val + 1) (coordinates I)
  rw [List.take_succ_eq_append_getElem t.lane.isLt] at hc
  unfold Tick.before Tick.after schedule
  rw [List.append_assoc, ← List.append_assoc
    (inLane p (t.activeLane p C D) ((laneSchedule p C D).take (t.gate.val + 1))),
    show inLane p _ ((laneSchedule p C D).take (t.gate.val + 1)) ++
      inLane p _ ((laneSchedule p C D).drop (t.gate.val + 1)) =
      inLane p (t.activeLane p C D) (laneSchedule p C D) from by
        simp only [inLane, ← List.map_append, List.take_append_drop]]
  conv_rhs => rw [← hc, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  simp only [Tick.activeLane, List.append_assoc]

/-- Restrict a labelled gate list to the locations in one lane. -/
def project (j : I) (gs : List (I × Spec)) : List Spec :=
  gs.filterMap fun g => if g.1 = j then some g.2 else none

private theorem project_append (j : I) (gs hs : List (I × Spec)) :
    project p j (gs ++ hs) = project p j gs ++ project p j hs :=
  List.filterMap_append

private theorem project_inLane (j k : I) (gs : List Spec) :
    project p j (inLane p k gs) = if k = j then gs else [] := by
  by_cases h : k = j
  · simp [project, inLane, h, List.filterMap_map]
  · simp [project, inLane, h, List.filterMap_map]

private theorem project_nodup (j : I) (coords : List I) (h : coords.Nodup) (gs : List Spec) :
    project p j (coords.flatMap fun k => inLane p k gs) = if j ∈ coords then gs else [] := by
  induction coords with
  | nil => simp [project]
  | cons k coords ih =>
    obtain ⟨hn, htail⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons, project_append, project_inLane, ih htail]
    by_cases he : k = j
    · subst k
      simp [hn]
    · simp [he, Ne.symm he]

theorem project_schedule (j : I) : project p j (schedule p C D) = laneSchedule p C D := by
  rw [schedule, project_nodup p j (coordinates I) (Finset.nodup_toList _)]
  simp [coordinates]

/-- A supported operator on one already allocated compiler lane. -/
noncomputable def onLane (j : I) (A : Matrix (Lane I p) (Lane I p) ℂ) :
    Matrix (Bank I p) (Bank I p) ℂ :=
  Matrix.piKronecker fun k => if k = j then A else 1

/-- Evaluation in the live bank basis, with the leftmost labelled gate
run first. Every gate is lifted to its own physical lane. -/
noncomputable def run : List (I × Spec) → Matrix (Bank I p) (Bank I p) ℂ
  | [] => 1
  | (j, a) :: rest => run rest * onLane p j a.addressed.op

theorem run_eq_lanes (gs : List (I × Spec)) :
    run p gs = Matrix.piKronecker fun j => eval ((project p j gs).map FeedbackGate.addressed) := by
  induction gs with
  | nil => exact Matrix.piKronecker_one.symm
  | cons g rest ih =>
    obtain ⟨j, a⟩ := g
    rw [run, ih, onLane, Matrix.piKronecker_mul]
    congr 1
    funext k
    by_cases h : k = j
    · subst k
      simp [project, eval]
    · simp [project, h, Ne.symm h]

theorem run_schedule : run p (schedule p C D) = predicateBank p C D := by
  simp only [run_eq_lanes, project_schedule, predicateBank]

/-- All declared ticks split the actual compiler bank, with exact
matrix equality before evaluating report or data in the final tail. -/
theorem Tick.ideal (t : Tick p C D) :
    run p (t.after p C D) * run p (t.before p C D) = predicateBank p C D := by
  simp only [run_eq_lanes, Matrix.piKronecker_mul, predicateBank]
  congr 1
  funext j
  rw [← eval_append, ← List.map_append, ← project_append, t.split p C D, project_schedule]

/-- A bank wire is idle exactly when it lies outside the active gate's
ports in the active lane. Every other lane remains allocated. -/
structure Slot where
  tick : Tick p C D
  lane : I
  wire : LaneSite I p
  idle : lane ≠ tick.activeLane p C D ∨ wire ∉ (tick.activeGate p C D).ports

/-- Replace the selected idle by an arbitrary single-wire linear map.
Its environment output is fixed, as in the original compiler fault API. -/
noncomputable def Slot.run (z : Slot p C D) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    Matrix (Bank I p) (Bank I p) ℂ :=
  FactoryCompilerClock.run p (z.tick.after p C D) *
    onLane p z.lane (ManyBody.placeAt (X := fun _ : LaneSite I p => ZMod p) z.wire K) *
    FactoryCompilerClock.run p (z.tick.before p C D)

theorem Slot.run_one (z : Slot p C D) : z.run p C D 1 = predicateBank p C D := by
  simp only [Slot.run, ManyBody.placeAt_one, onLane, ite_self, Matrix.piKronecker_one,
    Matrix.mul_one, z.tick.ideal p C D]

/-- Move an idle to a real gate of its own lane. This statement also
covers idles before that lane starts and after that lane finishes.
All other lanes and every workspace output keep the exact branch map. -/
theorem Slot.resolve (z : Slot p C D) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ f : FinalFactoryFault.PredicateCut p C D,
      z.run p C D K = FinalFactoryFault.predicateWithFault p C D z.lane f := by
  let E := ManyBody.placeAt (X := fun _ : LaneSite I p => ZMod p) z.wire K
  let pre := project p z.lane (z.tick.before p C D)
  let post := project p z.lane (z.tick.after p C D)
  have hcut : pre ++ post = laneSchedule p C D := by
    rw [← project_append, z.tick.split p C D, project_schedule]
  have ht : ∃ g ∈ pre ++ post, z.wire ∈ g.addressed.ports := by
    rw [hcut]
    exact FeedbackCircuit.tableSchedule_touches (PairedReplacement.predicateOffset p C D) z.wire
  have hE : E ∈ ManyBody.supportedOperators (fun _ : LaneSite I p => ZMod p) {z.wire} :=
    ManyBody.placeAt_mem_supportedOperators _ _
  obtain ⟨f, hf⟩ := AddressedIdle.relocate FeedbackGate.addressed pre post hE ht
  let r : FinalFactoryFault.PredicateCut p C D :=
    ⟨f.before, f.gate, f.after, hcut.symm.trans f.cut, f.op, f.supported⟩
  refine ⟨r, ?_⟩
  simp only [Slot.run, run_eq_lanes, onLane, Matrix.piKronecker_mul,
    FinalFactoryFault.predicateWithFault]
  congr 1
  funext j
  by_cases hj : j = z.lane
  · subst j
    simpa [r, AddressedIdle.Replacement.run] using hf.symm
  · rw [ite_eq_right hj, ite_eq_right hj, Matrix.mul_one, ← eval_append, ← List.map_append,
      ← project_append, z.tick.split p C D, project_schedule]

end FTQCLean.AharonovBenOr.FactoryCompilerClock
