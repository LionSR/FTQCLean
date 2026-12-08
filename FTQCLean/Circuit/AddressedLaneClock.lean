/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.AddressedIdle
import QICLean.Algebra.Kronecker.PiKronecker
import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# Serial clocks for independent addressed lanes

A gate occurrence carries a lane label. Both sides of a clock cut
factor into the local chronological lists. A single idle can then
be resolved inside its own lane, including across other lanes' ticks.
-/

open Matrix

namespace FTQCLean.AddressedLaneClock

open AddressedFaultSupport (Gate eval eval_append)

variable {I G : Type} [Fintype I]

/-- A fixed traversal of the finite set of lane labels. -/
noncomputable abbrev coordinates (I : Type) [Fintype I] : List I :=
  (Finset.univ : Finset I).toList

variable (gates : List G)

private def inLane (j : I) (gs : List G) : List (I × G) :=
  gs.map (j, ·)

/-- Every allocated lane runs the addressed gate list in the native
coordinate traversal. -/
noncomputable def schedule : List (I × G) :=
  (coordinates I).flatMap fun j => inLane j gates

theorem schedule_labels {T : Type} (label : I → G → T) :
    (schedule gates).map (fun x => label x.1 x.2) =
      (coordinates I).flatMap (fun j => gates.map (label j)) := by
  simp [schedule, inLane, List.map_flatMap, List.map_map, Function.comp_def]

/-- A serial tick has a unique lane-list index and a unique occurrence
in that lane's addressed list, even when gate specifications coincide. -/
structure Tick where
  lane : Fin (coordinates I).length
  gate : Fin gates.length

noncomputable def Tick.activeLane (t : Tick (I := I) gates) : I :=
  (coordinates I)[t.lane.val]

noncomputable def Tick.activeGate (t : Tick (I := I) gates) : G :=
  gates[t.gate.val]

/-- The clock puts the active gate before the disjoint idle slots. -/
noncomputable def Tick.before (t : Tick (I := I) gates) : List (I × G) :=
  ((coordinates I).take t.lane.val).flatMap (fun j => inLane j gates) ++
    inLane (t.activeLane gates) (gates.take (t.gate.val + 1))

noncomputable def Tick.after (t : Tick (I := I) gates) : List (I × G) :=
  inLane (t.activeLane gates) (gates.drop (t.gate.val + 1)) ++
    ((coordinates I).drop (t.lane.val + 1)).flatMap (fun j => inLane j gates)

/-- The named gate is the final active operation before the idle,
also when equal gate specifications occur elsewhere in the list. -/
theorem Tick.before_snoc (t : Tick (I := I) gates) :
    t.before gates =
      (((coordinates I).take t.lane.val).flatMap (fun j => inLane j gates) ++
        inLane (t.activeLane gates) (gates.take t.gate.val)) ++
        [(t.activeLane gates, t.activeGate gates)] := by
  unfold Tick.before
  rw [List.take_succ_eq_append_getElem t.gate.isLt]
  simp only [inLane, List.map_append, List.map_cons, List.map_nil, Tick.activeGate,
    List.append_assoc]

theorem Tick.split (t : Tick (I := I) gates) :
    t.before gates ++ t.after gates = schedule gates := by
  have hc := List.take_append_drop (t.lane.val + 1) (coordinates I)
  rw [List.take_succ_eq_append_getElem t.lane.isLt] at hc
  unfold Tick.before Tick.after schedule
  rw [List.append_assoc, ← List.append_assoc
    (inLane (t.activeLane gates) (gates.take (t.gate.val + 1))),
    show inLane _ (gates.take (t.gate.val + 1)) ++
      inLane _ (gates.drop (t.gate.val + 1)) =
      inLane (t.activeLane gates) gates from by
        simp only [inLane, ← List.map_append, List.take_append_drop]]
  conv_rhs => rw [← hc, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  simp only [Tick.activeLane, List.append_assoc]

omit [Fintype I] in
private theorem length_lanes (lanes : List I) :
    (lanes.flatMap (fun j => inLane j gates)).length = lanes.length * gates.length := by
  induction lanes with
  | nil => simp
  | cons j js ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp only [inLane, List.length_map, List.length_cons, Nat.succ_mul]
    exact Nat.add_comm _ _

theorem length_schedule :
    (schedule (I := I) gates).length = (coordinates I).length * gates.length :=
  length_lanes gates (coordinates I)

/-- The actual serial list position of a lane visit and its addressed
gate. The position distinguishes equal gate labels. -/
def Tick.position (t : Tick (I := I) gates) : ℕ :=
  t.lane.val * gates.length + t.gate.val

theorem Tick.position_lt (t : Tick (I := I) gates) :
    t.position gates < (schedule (I := I) gates).length := by
  have h := Nat.mul_le_mul_right gates.length (Nat.succ_le_of_lt t.lane.isLt)
  rw [Nat.succ_mul] at h
  have hg := t.gate.isLt
  rw [length_schedule, Tick.position]
  omega

theorem Tick.getElem_position (t : Tick (I := I) gates) :
    (schedule (I := I) gates)[t.position gates]'(t.position_lt gates) =
      (t.activeLane gates, t.activeGate gates) := by
  let prior := ((coordinates I).take t.lane.val).flatMap (fun j => inLane j gates) ++
    inLane (t.activeLane gates) (gates.take t.gate.val)
  have hp : prior.length = t.position gates := by
    dsimp only [prior]
    rw [List.length_append, length_lanes]
    simp only [inLane, List.length_map, List.length_take,
      Nat.min_eq_left (Nat.le_of_lt t.lane.isLt),
      Nat.min_eq_left (Nat.le_of_lt t.gate.isLt), Tick.position]
  have hs : schedule (I := I) gates =
      prior ++ (t.activeLane gates, t.activeGate gates) :: t.after gates := by
    rw [← t.split, t.before_snoc, List.append_assoc]
    rfl
  have he : (schedule (I := I) gates)[t.position gates]? =
      some (t.activeLane gates, t.activeGate gates) := by
    rw [hs, List.getElem?_append_right (Nat.le_of_eq hp), hp, Nat.sub_self]
    rfl
  exact Option.some.inj ((List.getElem?_eq_getElem (t.position_lt gates)).symm.trans he)

/-- Map the exact native prefix, separating completed lanes from the
current lane's gate prefix. This also applies to changing wire bases. -/
theorem Tick.take_position_map {T : Type} (t : Tick (I := I) gates)
    (label : I → G → T) (after : Bool) :
    ((schedule gates).map (fun x => label x.1 x.2)).take (t.position gates + after.toNat) =
      ((coordinates I).take t.lane.val).flatMap (fun j => gates.map (label j)) ++
        (gates.take (t.gate.val + after.toNat)).map (label (t.activeLane gates)) := by
  have hlen : (t.before gates).length = t.position gates + 1 := by
    unfold Tick.before Tick.position
    rw [List.length_append, length_lanes]
    simp only [List.length_take, inLane, List.length_map,
      Nat.min_eq_left (Nat.le_of_lt t.lane.isLt), Nat.min_eq_left t.gate.isLt]
    omega
  have htake : (schedule gates).take (t.position gates + 1) = t.before gates := by
    rw [← t.split, ← hlen, List.take_left]
  cases after with
  | true =>
    simp only [Bool.toNat_true, ← List.map_take, htake, Tick.before, List.map_append,
      List.map_flatMap, inLane, List.map_map, Function.comp_def]
  | false =>
    have hs := congrArg (List.take (t.position gates)) htake
    rw [List.take_take, Nat.min_eq_left (Nat.le_succ _), t.before_snoc] at hs
    have hp : (((coordinates I).take t.lane.val).flatMap (fun j => inLane j gates) ++
        inLane (t.activeLane gates) (gates.take t.gate.val)).length = t.position gates := by
      rw [List.length_append, length_lanes]
      simp only [inLane, List.length_map, List.length_take,
        Nat.min_eq_left (Nat.le_of_lt t.lane.isLt),
        Nat.min_eq_left (Nat.le_of_lt t.gate.isLt), Tick.position]
    rw [← hp, List.take_left, hp] at hs
    simp only [Bool.toNat_false, Nat.add_zero, ← List.map_take, hs, List.map_append,
      List.map_flatMap, inLane, List.map_map, Function.comp_def]

/-- Recover the lane and gate from a genuine serial list position.
An empty lane program has no serial positions. -/
theorem exists_tick_at (n : Fin (schedule (I := I) gates).length) :
    ∃ t : Tick (I := I) gates, t.position gates = n.val := by
  have hn : n.val < (coordinates I).length * gates.length := by
    simpa only [length_schedule] using n.isLt
  have hg : 0 < gates.length := by
    by_contra h
    have hz : gates.length = 0 := by omega
    simp [hz] at hn
  refine ⟨⟨⟨n.val / gates.length, ?_⟩, ⟨n.val % gates.length, Nat.mod_lt _ hg⟩⟩, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul hg).mpr hn
  · simp only [Tick.position]
    rw [Nat.mul_comm, Nat.div_add_mod]

variable [DecidableEq I]

/-- Restrict a labelled gate list to the locations in one lane. -/
def project (j : I) (gs : List (I × G)) : List G :=
  gs.filterMap fun g => if g.1 = j then some g.2 else none

omit [Fintype I] in
private theorem project_append (j : I) (gs hs : List (I × G)) :
    project j (gs ++ hs) = project j gs ++ project j hs :=
  List.filterMap_append

omit [Fintype I] in
private theorem project_inLane (j k : I) (gs : List G) :
    project j (inLane k gs) = if k = j then gs else [] := by
  by_cases h : k = j
  · simp [project, inLane, h, List.filterMap_map]
  · simp [project, inLane, h, List.filterMap_map]

omit [Fintype I] in
private theorem project_nodup (j : I) (coords : List I) (h : coords.Nodup) (gs : List G) :
    project j (coords.flatMap fun k => inLane k gs) = if j ∈ coords then gs else [] := by
  induction coords with
  | nil => simp [project]
  | cons k coords ih =>
    obtain ⟨hn, htail⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons, project_append, project_inLane, ih htail]
    by_cases he : k = j
    · subst k
      simp [hn]
    · simp [he, Ne.symm he]

theorem project_schedule (j : I) : project j (schedule gates) = gates := by
  rw [schedule, project_nodup j (coordinates I) (Finset.nodup_toList _)]
  simp [coordinates]

variable {S : Type} [Fintype S] [DecidableEq S] (p : ℕ) [NeZero p]
variable (address : G → Gate (fun _ : S => ZMod p))

local notation "Lane" => S → ZMod p
local notation "Bank" => I → S → ZMod p

/-- A supported operator on one already allocated compiler lane. -/
noncomputable def onLane (j : I) (A : Matrix Lane Lane ℂ) :
    Matrix Bank Bank ℂ :=
  Matrix.piKronecker fun k => if k = j then A else 1

/-- All lanes evaluate their unchanged program. -/
noncomputable def idealBank : Matrix Bank Bank ℂ :=
  Matrix.piKronecker fun _ : I => eval (gates.map address)

/-- Evaluate a replacement of the full operator of one lane. -/
noncomputable def bankWithLane (j : I) (M : Matrix Lane Lane ℂ) : Matrix Bank Bank ℂ :=
  Matrix.piKronecker fun k => if k = j then M else eval (gates.map address)

/-- Evaluation in the live bank basis, with the leftmost labelled gate
run first. Every gate is lifted to its own physical lane. -/
noncomputable def run : List (I × G) → Matrix Bank Bank ℂ
  | [] => 1
  | (j, a) :: rest => run rest * onLane p j (address a).op

theorem run_eq_lanes (gs : List (I × G)) :
    run p address gs = Matrix.piKronecker fun j => eval ((project j gs).map address) := by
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

theorem run_schedule :
    run p address (schedule (I := I) gates) =
      idealBank (I := I) (gates := gates) (p := p) address := by
  simp only [run_eq_lanes, project_schedule, idealBank]

/-- An idle with identity action leaves the complete compiler bank. -/
theorem Tick.ideal (t : Tick (I := I) gates) :
    run p address (t.after gates) * run p address (t.before gates) =
      idealBank (I := I) (gates := gates) (p := p) address := by
  simp only [run_eq_lanes, Matrix.piKronecker_mul, idealBank]
  congr 1
  funext j
  rw [← eval_append, ← List.map_append, ← project_append, t.split gates, project_schedule]

/-- A bank wire is idle exactly when it lies outside the active gate's
ports in the active lane. Every other lane remains allocated. -/
structure Slot where
  tick : Tick (I := I) gates
  lane : I
  wire : S
  idle : lane ≠ tick.activeLane gates ∨ wire ∉ (address (tick.activeGate gates)).ports

/-- Replace the selected idle by an arbitrary single-wire linear map.
Its environment output is fixed, as in the original compiler fault API. -/
noncomputable def Slot.run (z : Slot (I := I) gates p address) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    Matrix Bank Bank ℂ :=
  AddressedLaneClock.run p address (z.tick.after gates) *
    onLane p z.lane (ManyBody.placeAt (X := fun _ : S => ZMod p) z.wire K) *
    AddressedLaneClock.run p address (z.tick.before gates)

theorem Slot.run_one (z : Slot (I := I) gates p address) :
    z.run gates p address 1 = idealBank (I := I) (gates := gates) (p := p) address := by
  simp only [Slot.run, ManyBody.placeAt_one, onLane, ite_self, Matrix.piKronecker_one,
    Matrix.mul_one, z.tick.ideal gates p address]

/-- A fault at a cut of the serial lane circuit can be folded into a
touching gate, before or after the cut, in its own lane. -/
theorem resolve_at_cut (pre post : List (I × G)) (j : I) (s : S)
    (h : pre ++ post = schedule gates) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (htouch : ∃ g ∈ gates, s ∈ (address g).ports) :
    ∃ f : AddressedIdle.Replacement address gates,
      run p address post * onLane p j (ManyBody.placeAt (X := fun _ : S => ZMod p) s K) *
        run p address pre = bankWithLane (gates := gates) (p := p) address j f.run := by
  let E := ManyBody.placeAt (X := fun _ : S => ZMod p) s K
  have hcut : project j pre ++ project j post = gates := by
    rw [← project_append, h, project_schedule]
  have ht : ∃ g ∈ project j pre ++ project j post, s ∈ (address g).ports := hcut.symm ▸ htouch
  have hE : E ∈ ManyBody.supportedOperators (fun _ : S => ZMod p) {s} :=
    ManyBody.placeAt_mem_supportedOperators _ _
  obtain ⟨f, hf⟩ := AddressedIdle.relocate address (project j pre) (project j post) hE ht
  let r : AddressedIdle.Replacement address gates :=
    ⟨f.before, f.gate, f.after, hcut.symm.trans f.cut, f.op, f.supported⟩
  refine ⟨r, ?_⟩
  simp only [run_eq_lanes, onLane, Matrix.piKronecker_mul, bankWithLane]
  congr 1
  funext k
  by_cases hk : k = j
  · subst k
    simpa [r, AddressedIdle.Replacement.run] using hf.symm
  · rw [ite_eq_right hk, ite_eq_right hk, Matrix.mul_one, ← eval_append, ← List.map_append,
      ← project_append, h, project_schedule]

/-- Move an idle at an indexed tick to a real gate of its own lane.
All other lane matrices stay ideal. -/
theorem Slot.resolve (z : Slot (I := I) gates p address) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (htouch : ∃ g ∈ gates, z.wire ∈ (address g).ports) :
    ∃ f : AddressedIdle.Replacement address gates,
      z.run gates p address K = bankWithLane (gates := gates) (p := p) address z.lane f.run :=
  resolve_at_cut gates p address _ _ z.lane z.wire (z.tick.split gates) K htouch

end FTQCLean.AddressedLaneClock
