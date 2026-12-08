/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.AddressedIdle
import FTQCLean.FT.AharonovBenOr.ElementaryReplacement

/-!
# Serial execution of allocated private compiler lanes

A labelled tick is one addressed arithmetic gate in an allocated lane.
The same local gate list runs in every lane. Factoring the bank into
lane matrices makes a single idle replacement exact even when another
lane is active.
-/

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryLaneClock

open ElementaryReplacement (coordinates)
open AddressedFaultSupport (eval eval_append)

variable {I S : Type} [Fintype I]
variable (p : ℕ)

local notation "Spec" => FeedbackGate S p
local notation "Lane" => S → ZMod p
local notation "Bank" => I → S → ZMod p

variable (gates : List (FeedbackGate S p))

private def inLane (j : I) (gs : List Spec) : List (I × Spec) :=
  gs.map (j, ·)

/-- Every allocated lane runs the addressed gate list in the native
coordinate traversal. -/
noncomputable def schedule : List (I × Spec) :=
  (coordinates I).flatMap fun j => inLane p j gates

theorem schedule_labels {T : Type} (label : I → Spec → T) :
    (schedule p gates).map (fun x => label x.1 x.2) =
      (coordinates I).flatMap (fun j => gates.map (label j)) := by
  simp [schedule, inLane, List.map_flatMap, List.map_map, Function.comp_def]

/-- A serial tick has a unique lane-list index and a unique occurrence
in that lane's addressed list, even when gate specifications coincide. -/
structure Tick where
  lane : Fin (coordinates I).length
  gate : Fin gates.length

noncomputable def Tick.activeLane (t : Tick (I := I) p gates) : I :=
  (coordinates I)[t.lane.val]

noncomputable def Tick.activeGate (t : Tick (I := I) p gates) : Spec :=
  gates[t.gate.val]

/-- The clock puts the active gate before the disjoint idle slots. -/
noncomputable def Tick.before (t : Tick (I := I) p gates) : List (I × Spec) :=
  ((coordinates I).take t.lane.val).flatMap (fun j => inLane p j gates) ++
    inLane p (t.activeLane p gates) (gates.take (t.gate.val + 1))

noncomputable def Tick.after (t : Tick (I := I) p gates) : List (I × Spec) :=
  inLane p (t.activeLane p gates) (gates.drop (t.gate.val + 1)) ++
    ((coordinates I).drop (t.lane.val + 1)).flatMap (fun j => inLane p j gates)

/-- The named gate is the final active operation before the idle,
also when equal gate specifications occur elsewhere in the list. -/
theorem Tick.before_snoc (t : Tick (I := I) p gates) :
    t.before p gates =
      (((coordinates I).take t.lane.val).flatMap (fun j => inLane p j gates) ++
        inLane p (t.activeLane p gates) (gates.take t.gate.val)) ++
        [(t.activeLane p gates, t.activeGate p gates)] := by
  unfold Tick.before
  rw [List.take_succ_eq_append_getElem t.gate.isLt]
  simp only [inLane, List.map_append, List.map_cons, List.map_nil, Tick.activeGate,
    List.append_assoc]

theorem Tick.split (t : Tick (I := I) p gates) :
    t.before p gates ++ t.after p gates = schedule p gates := by
  have hc := List.take_append_drop (t.lane.val + 1) (coordinates I)
  rw [List.take_succ_eq_append_getElem t.lane.isLt] at hc
  unfold Tick.before Tick.after schedule
  rw [List.append_assoc, ← List.append_assoc
    (inLane p (t.activeLane p gates) (gates.take (t.gate.val + 1))),
    show inLane p _ (gates.take (t.gate.val + 1)) ++
      inLane p _ (gates.drop (t.gate.val + 1)) =
      inLane p (t.activeLane p gates) gates from by
        simp only [inLane, ← List.map_append, List.take_append_drop]]
  conv_rhs => rw [← hc, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  simp only [Tick.activeLane, List.append_assoc]

variable [DecidableEq I]

/-- Restrict a labelled gate list to the locations in one lane. -/
def project (j : I) (gs : List (I × Spec)) : List Spec :=
  gs.filterMap fun g => if g.1 = j then some g.2 else none

omit [Fintype I] in
private theorem project_append (j : I) (gs hs : List (I × Spec)) :
    project p j (gs ++ hs) = project p j gs ++ project p j hs :=
  List.filterMap_append

omit [Fintype I] in
private theorem project_inLane (j k : I) (gs : List Spec) :
    project p j (inLane p k gs) = if k = j then gs else [] := by
  by_cases h : k = j
  · simp [project, inLane, h, List.filterMap_map]
  · simp [project, inLane, h, List.filterMap_map]

omit [Fintype I] in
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

theorem project_schedule (j : I) : project p j (schedule p gates) = gates := by
  rw [schedule, project_nodup p j (coordinates I) (Finset.nodup_toList _)]
  simp [coordinates]

variable [Fintype S] [DecidableEq S] [Fact p.Prime]

/-- A supported operator on one already allocated compiler lane. -/
noncomputable def onLane (j : I) (A : Matrix Lane Lane ℂ) :
    Matrix Bank Bank ℂ :=
  Matrix.piKronecker fun k => if k = j then A else 1

/-- All lanes evaluate their unchanged program. -/
noncomputable def idealBank : Matrix Bank Bank ℂ :=
  Matrix.piKronecker fun _ : I => eval (gates.map FeedbackGate.addressed)

/-- Evaluate a replacement of the full operator of one lane. -/
noncomputable def bankWithLane (j : I) (M : Matrix Lane Lane ℂ) : Matrix Bank Bank ℂ :=
  Matrix.piKronecker fun k => if k = j then M else eval (gates.map FeedbackGate.addressed)

/-- Evaluation in the live bank basis, with the leftmost labelled gate
run first. Every gate is lifted to its own physical lane. -/
noncomputable def run : List (I × Spec) → Matrix Bank Bank ℂ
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

theorem run_schedule : run p (schedule (I := I) p gates) = idealBank (I := I) p gates := by
  simp only [run_eq_lanes, project_schedule, idealBank]

/-- An idle with identity action leaves the complete compiler bank. -/
theorem Tick.ideal (t : Tick (I := I) p gates) :
    run p (t.after p gates) * run p (t.before p gates) = idealBank (I := I) p gates := by
  simp only [run_eq_lanes, Matrix.piKronecker_mul, idealBank]
  congr 1
  funext j
  rw [← eval_append, ← List.map_append, ← project_append, t.split p gates, project_schedule]

/-- A bank wire is idle exactly when it lies outside the active gate's
ports in the active lane. Every other lane remains allocated. -/
structure Slot where
  tick : Tick (I := I) p gates
  lane : I
  wire : S
  idle : lane ≠ tick.activeLane p gates ∨ wire ∉ (tick.activeGate p gates).ports

/-- Replace the selected idle by an arbitrary single-wire linear map.
Its environment output is fixed, as in the original compiler fault API. -/
noncomputable def Slot.run (z : Slot (I := I) p gates) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    Matrix Bank Bank ℂ :=
  FactoryLaneClock.run p (z.tick.after p gates) *
    onLane p z.lane (ManyBody.placeAt (X := fun _ : S => ZMod p) z.wire K) *
    FactoryLaneClock.run p (z.tick.before p gates)

theorem Slot.run_one (z : Slot (I := I) p gates) :
    z.run p gates 1 = idealBank (I := I) p gates := by
  simp only [Slot.run, ManyBody.placeAt_one, onLane, ite_self, Matrix.piKronecker_one,
    Matrix.mul_one, z.tick.ideal p gates]

/-- Move an idle to a real gate of its own lane. This statement also
covers idles before that lane starts and after that lane finishes.
All other lanes and every workspace output keep the exact branch map. -/
theorem Slot.resolve (z : Slot (I := I) p gates) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (htouch : ∃ g ∈ gates, z.wire ∈ g.addressed.ports) :
    ∃ f : AddressedIdle.Replacement FeedbackGate.addressed gates,
      z.run p gates K = bankWithLane p gates z.lane f.run := by
  let E := ManyBody.placeAt (X := fun _ : S => ZMod p) z.wire K
  let pre := project p z.lane (z.tick.before p gates)
  let post := project p z.lane (z.tick.after p gates)
  have hcut : pre ++ post = gates := by
    rw [← project_append, z.tick.split p gates, project_schedule]
  have ht : ∃ g ∈ pre ++ post, z.wire ∈ g.addressed.ports := by
    rw [hcut]
    exact htouch
  have hE : E ∈ ManyBody.supportedOperators (fun _ : S => ZMod p) {z.wire} :=
    ManyBody.placeAt_mem_supportedOperators _ _
  obtain ⟨f, hf⟩ := AddressedIdle.relocate FeedbackGate.addressed pre post hE ht
  let r : AddressedIdle.Replacement FeedbackGate.addressed gates :=
    ⟨f.before, f.gate, f.after, hcut.symm.trans f.cut, f.op, f.supported⟩
  refine ⟨r, ?_⟩
  simp only [Slot.run, run_eq_lanes, onLane, Matrix.piKronecker_mul,
    bankWithLane]
  congr 1
  funext j
  by_cases hj : j = z.lane
  · subst j
    simpa [r, AddressedIdle.Replacement.run] using hf.symm
  · rw [ite_eq_right hj, ite_eq_right hj, Matrix.mul_one, ← eval_append, ← List.map_append,
      ← project_append, z.tick.split p gates, project_schedule]

end FTQCLean.AharonovBenOr.FactoryLaneClock
