/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Library

/-!
# Recursive thresholds of the polynomial machine

The aligned library with trace and idle gates, and thresholds under independent, joint and coherent
noise with physical decoding.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)
local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)

/-!
## A recursive stochastic threshold for the concrete polynomial library

The physical occurrence set is taken from the recursively compiled
net. Its complete correlated record is retained when choosing the
replacement channels. This version has pure source labels, charged
preparations and ideal basis reports with recursive postprocessing.
-/

section

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp
local notation "Pc" => polynomialCoding f hp hk

open PhysicalClock

variable {A B : Ports} {O : Type}

local notation "D" => physicalLibrary f hp hk hb

theorem machine_sparse {r : ℕ} (v : Net G₁ J A B)
    (a : J → Labels (D).slots r)
    (w : LevelReduction.Hardware G₁ (sites (D).slots r J))
    (ha : ∀ j, Labels.Sparse 1 (a j))
    (i : ((D).book.decoded Pc r v a w).Index) :
    ((D).book.decoded Pc r v a w).op i ∈ v.path (fun _ => false) :=
  Book.LocalRule.sparse_path (c := Pc) (f.library_rule hp hk hb) r v a w ha i

variable [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

theorem machine_threshold :
    0 < cap (D).slots 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ v : Net G₁ J LevelReduction.start B, v.Simple → v.Numbered → v.Timed →
      ∀ read : LevelReduction.Wire B Σp → O,
      let r := depth 1 v.events.length ε
      (D).book.Overhead f.machineTime (D).capacity 1 ε r v ∧
      Fintype.card ((D).book.Occurrence r v) = ((D).book.compile r v).events.length ∧
      (D).book.Accurate Pc r v read (cap (D).slots 1) ε := by
  refine ⟨cap_pos _ _, ?_⟩
  intro ε hε v hv hn ht read
  exact Book.LocalRule.physical_threshold (c := Pc) (f.library_rule hp hk hb)
    (f.library_schedule hp hk hb) f.machineTime_pos (D).capacity_pos (D).slots_pos
    (by decide) v hv hn ht read hε

theorem machine_uniform (v : X → Net G₁ J LevelReduction.start B)
    (hv : ∀ x, (v x).Simple) (hn : ∀ x, (v x).Numbered) (ht : ∀ x, (v x).Timed)
    (read : LevelReduction.Wire B Σp → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Fintype.card J) ε
    ∀ x, (D).book.Overhead f.machineTime (D).capacity 1 ε r (v x) ∧
      (D).book.Accurate Pc r (v x) read (cap (D).slots 1) ε := by
  intro r x
  have h := (f.machine_threshold hp hk hb).2 ε hε (v x) (hv x) (hn x) (ht x) read
  dsimp only at h
  rw [(hn x).count] at h
  exact ⟨h.1, h.2.2⟩

end

/-!
## A concrete polynomial threshold without an implementation hypothesis

The rate and the recursive library are fixed before any source or
noise law is given. The source can prepare, compute and wait. The
comparison in this statement needs no discarded source ports, while
the implementation internally uses many physical discards.
-/

section

open PhysicalClock

def retains : {A B : Ports} → Net G₁ J A B → Prop
  | _, _, .gate _ g => g ≠ Sum.inr Extra.discard
  | _, _, .thenDo u v => retains u ∧ retains v
  | _, _, .both u v => retains u ∧ retains v
  | _, _, .wires u _ _ => retains u

theorem pure_symbol (g : (polynomialAlphabet p).Symbol) (h : g ≠ Sum.inr Extra.discard) :
    SingleLine ((polynomialAlphabet p).gate g) := by
  rcases g with ⟨b, g⟩ | g
  · exact single_line g.matrix
  cases g with
  | fourier a => exact single_line (rotation a)
  | toffoli => exact single_line (forwardMatrix (productShift p))
  | blank => exact single_line (blankVector p)
  | discard => exact False.elim (h rfl)

theorem retains_simple {A B : Ports} {v : Net G₁ J A B} (h : retains v) : v.Simple := by
  induction v with
  | gate j g => exact pure_symbol g h
  | thenDo _ _ a b => exact ⟨a h.1, b h.2⟩
  | both _ _ a b => exact ⟨a h.1, b h.2⟩
  | wires _ _ _ a => exact a h

namespace Thirteen

attribute [local instance] prime

theorem radius : 0 < frame.budget := by rw [Thirteen.single]; decide

def scripts := frame.physicalLibrary positive radius Thirteen.single

def recipes := scripts.book

def comparison := frame.polynomialCoding positive radius

def rate : ℝ := cap scripts.slots 1

theorem rate_pos : 0 < rate := cap_pos _ _

theorem reduction : recipes.LocalRule frame.nativeBoundary 1 :=
  frame.library_rule positive radius Thirteen.single

variable {O : Type} {B : Ports} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

theorem retained_threshold (v : Net (polynomialAlphabet 17) J LevelReduction.start B)
    (hv : retains v) (hn : v.Numbered) (ht : v.Timed)
    (read : LevelReduction.Wire B (fieldPorts 17) → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 v.events.length ε
    0 < rate ∧ recipes.Overhead frame.machineTime scripts.capacity 1 ε r v ∧
    Fintype.card (recipes.Occurrence r v) = (recipes.compile r v).events.length ∧
    ∀ (Ω : Type) [Fintype Ω] (law : FaultRecordLaw (recipes.Occurrence r v) Ω),
      (∀ j, law.rates j ≤ rate) →
      ∀ d : Finset (recipes.Occurrence r v) × Ω →
        LevelReduction.Hardware (polynomialAlphabet 17) (sites scripts.slots r J),
      IsProbDist (recipes.measured comparison r v read law d) ∧
        statDist (recipes.measured comparison r v read law d) (v.expected read) ≤ ε :=
  ⟨rate_pos, (frame.machine_threshold positive radius Thirteen.single).2 ε hε v
    (retains_simple hv) hn ht read⟩

end Thirteen

end

/-!
## All timed circuits over the polynomial alphabet

Both loading and tracing are ordinary source operations. The comparison
applies to mixed states from intermediate discards. It uses no assumption
on the source beyond numbering and timing for the resource bounds.
-/

section

/-- Closure under all source vertices, including internal discards.
The auxiliary copy of the blank and the idle are used only in the proof. -/
theorem polynomial_retainable {A B : Ports} (u : Net G₁ J A B) : Retainable u := by
  apply Retainable.of_symbols _ u
  intro j g
  let idle : Net G₁ J one one := .gate (G := G₁) j (Sum.inl ⟨false, .idle⟩)
  have hi : idle.Simple := pure_symbol (p := p) (Sum.inl ⟨false, .idle⟩)
    (by intro h; cases h)
  by_cases he : g = Sum.inr Extra.discard
  · subst g
    exact Retainable.drop _ idle hi
  exact Retainable.simple (pure_symbol g he) (.gate (G := G₁) j (Sum.inr Extra.blank))
    (pure_symbol (p := p) (Sum.inr Extra.blank) (by intro h; cases h)) idle hi

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp
local notation "Pc" => polynomialCoding f hp hk

open PhysicalClock

variable {A B : Ports} {O : Type}

local notation "D" => physicalLibrary f hp hk hb

theorem machine_output {r : ℕ} [DecidableEq O] (v : Net G₁ J LevelReduction.start B)
    (read : LevelReduction.Wire B Σp → O) (a : J → Labels (D).slots r)
    (w : LevelReduction.Hardware G₁ (sites (D).slots r J)) (ha : ∀ j, Labels.Sparse 1 (a j)) :
    (D).book.output Pc r v read a w = v.expected read :=
  Book.LocalRule.retained_output (c := Pc) (f.library_rule hp hk hb) v
    (polynomial_retainable v) read a w ha

variable [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

theorem machine_total :
    0 < cap (D).slots 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ v : Net G₁ J LevelReduction.start B, v.Numbered → v.Timed →
      ∀ read : LevelReduction.Wire B Σp → O,
      let r := depth 1 v.events.length ε
      (D).book.Overhead f.machineTime (D).capacity 1 ε r v ∧
      Fintype.card ((D).book.Occurrence r v) = ((D).book.compile r v).events.length ∧
      (D).book.Accurate Pc r v read (cap (D).slots 1) ε := by
  refine ⟨cap_pos _ _, ?_⟩
  intro ε hε v hn ht read
  exact Book.LocalRule.retained_threshold (c := Pc) (f.library_rule hp hk hb)
    (f.library_schedule hp hk hb) f.machineTime_pos (D).capacity_pos (D).slots_pos
    (by decide) v (polynomial_retainable v) hn ht read hε

theorem machine_total_uniform (v : X → Net G₁ J LevelReduction.start B)
    (hn : ∀ x, (v x).Numbered) (ht : ∀ x, (v x).Timed)
    (read : LevelReduction.Wire B Σp → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Fintype.card J) ε
    ∀ x, (D).book.Overhead f.machineTime (D).capacity 1 ε r (v x) ∧
      (D).book.Accurate Pc r (v x) read (cap (D).slots 1) ε := by
  intro r x
  have h := (f.machine_total hp hk hb).2 ε hε (v x) (hn x) (ht x) read
  dsimp only at h
  rw [(hn x).count] at h
  exact ⟨h.1, h.2.2⟩

end

/-!
## The trace and idle symbols in the polynomial alphabet

A discard is paired with the identity on its input. This choice
is made syntactically and is independent of physical noise.
-/

def idleLabel (p : ℕ) [Fact p.Prime] : (polynomialAlphabet p).Symbol :=
  Sum.inl ⟨false, .idle⟩

def traceLabel (p : ℕ) [Fact p.Prime] : (polynomialAlphabet p).Symbol :=
  Sum.inr Extra.discard

def emptyView : LevelReduction.start → one := Empty.elim

inductive ReleasePair (p : ℕ) [Fact p.Prime] :
    ∀ g e : (polynomialAlphabet p).Symbol,
      ((polynomialAlphabet p).input g → (polynomialAlphabet p).input e) →
      ((polynomialAlphabet p).output g → (polynomialAlphabet p).output e) → Prop
  | trace : ReleasePair p (traceLabel p) (idleLabel p) id emptyView

def companion (p : ℕ) [Fact p.Prime] : Companion (polynomialAlphabet p) where
  paired := ReleasePair p
  empty := by
    intro g e i o h
    cases h
    exact ⟨fun x => Empty.elim x⟩

theorem paired_leaf : PairedScript (companion p) (drop p).net
    (PolynomialMachine.single (.idle : FieldGate p false)).net := by
  refine ⟨⟨fun x => Empty.elim x⟩, ?_⟩
  intro m e
  refine ⟨fun _ => e (), rfl, ?_⟩
  intro o
  have he : o = emptyView := funext fun x => Empty.elim x
  rw [he]
  exact Shadow.sink (R := companion p) (e ()) (ReleasePair.trace (p := p))

theorem polynomial_complete {A B : Ports} (u : Net G₁ J A B) : Completed (companion p) u := by
  apply Completed.of_symbols _ u
  intro j g
  let idle : Net G₁ J one one := .gate (G := G₁) j (idleLabel p)
  have hi : idle.Simple := pure_symbol (p := p) (idleLabel p) (by intro h; cases h)
  by_cases he : g = Sum.inr Extra.discard
  · subst g
    refine ⟨one, .wires idle (Equiv.refl _) (hideAll one), hi, ?_, idle, hi⟩
    have ht : Shadow (companion p) id emptyView (Net.gate (G := G₁) j (traceLabel p)) idle :=
      Shadow.sink (R := companion p) j (ReleasePair.trace (p := p))
    exact ht.reroute _ _ (fun _ => rfl) (fun x => Empty.elim x)
  exact Spare.simple (pure_symbol g he) (.gate (G := G₁) j (Sum.inr Extra.blank))
    (pure_symbol (p := p) (Sum.inr Extra.blank) (by intro h; cases h)) idle hi

section

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp
local notation "Pc" => polynomialCoding f hp hk

/-!
## A final idle tick aligned with every physical discard

The comparison idle executes both recovery passes and the charged
waits of the release. Only the final layer replaces the output
traces by single-site identity gates.
-/

section

variable {w : ℕ}

def lastIdle (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (p : ℕ) [Fact p.Prime] :=
  LevelReduction.Program.Batch.assemble (t := 1)
    (fun _ : I => PolynomialMachine.single (.idle : FieldGate p false)) (fun _ => rfl)

def keepBody (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (p w : ℕ) [Fact p.Prime] :=
  (delay (cell p) I (w - 1)).seq (lastIdle I p).program

theorem keep_time (hw : 1 ≤ w) : (keepBody I p w).time = w + 1 := by
  rw [keepBody, LevelReduction.Program.seq_time, delay_time, LevelReduction.Program.Batch.time]
  omega

theorem keep_moves : Moves (keepBody I p w) 1 f.encodeWord f.encodeWord := by
  have hk : Moves (lastIdle I p).program 1 f.encodeWord f.encodeWord := by
    intro n R hn ha
    have hh := batch_moves (k := 1) (lastIdle I p) (F := fun _ => 1)
      (fun _ => by simp) (fun _ => idle_matrix.line) f.encodeWord hn ha
    simpa only [Matrix.piKron_one, Matrix.one_mul] using hh
  intro n A hn ha
  exact Moves.seq (delay_moves (w - 1) f.encodeWord) hk hn ha

def keepPart (hb : f.budget = 1) (hw : 1 ≤ w) :
    TimedPart G₁ Pc (alphabetSpace G₁ (idleLabel p)) (f.guardTime w) := by
  refine (f.singleBank hp hk).guard (f.single_site hp hk hb) _ (keepBody I p w).net
    (keepBody I p w).timed (keep_time hw) ?_
  intro m u he
  have h : (1 : Act Σp one one) ∈ alphabetSpace G₁ (idleLabel p) :=
    field_allowed (.idle : FieldGate p false)
  refine f.cell_carries hp hk h ?_ he
  have hr : Layout.readGate (cell p) (cell p) (1 : Act Σp one one) = 1 :=
    Layout.read_one (L := cell p)
  rw [hr, Matrix.mul_one]
  intro n A hn ha
  exact f.keep_moves (w := w) hn ha

theorem paired_bodies : PairedScript (companion p)
    (discardBody I p w).net (keepBody I p w).net := by
  have h := PairedScript.batch (u := drop p)
    (v := PolynomialMachine.single (.idle : FieldGate p false)) paired_leaf
    (t := 1) rfl rfl I
  exact h.before (delay (cell p) I (w - 1)).net

theorem paired_parts (hb : f.budget = 1) (hw : 1 ≤ w) :
    PairedScript (companion p)
      (f.releasePart hp hk hb hw).net (f.keepPart hp hk hb hw).net :=
  ((paired_bodies (w := w)).before (f.singleBank hp hk).net).before (f.singleBank hp hk).net

end

/-!
## A recursively aligned polynomial library

The computation code is unchanged. The idle ends with a bank of
identity gates, one per corresponding trace. Those gates reuse the
same slot names in the two alternative recipes for a vertex.
-/

section

open _root_.Classical in
def synchronizedPart (g : (polynomialAlphabet p).Symbol) :
    TimedPart G₁ Pc (alphabetSpace G₁ g) f.machineTime :=
  if h : g = idleLabel p then h.symm ▸ f.keepPart hp hk hb f.field_fits
  else f.machinePart hp hk hb g

def jointScripts : ScriptBook G₁ Γi f.machineTime :=
  TimedPart.collect (f.synchronizedPart hp hk hb)

local notation "D" => jointScripts f hp hk hb

theorem distinct_labels : traceLabel p ≠ idleLabel p := by
  intro h
  cases h

theorem paired_code : PairedScript (companion p)
    ((D).code (traceLabel p)) ((D).code (idleLabel p)) := by
  change PairedScript _ (f.synchronizedPart hp hk hb (traceLabel p)).net
    (f.synchronizedPart hp hk hb (idleLabel p)).net
  rw [synchronizedPart, dite_eq_right distinct_labels, synchronizedPart, dite_eq_left rfl]
  exact f.paired_parts hp hk hb f.field_fits

theorem synchronized_names :
    ∃ n : ∀ g, (D).Naming g, ((D).named n).Aligned (companion p) := by
  classical
  let D₀ := D
  obtain ⟨d, hd, he⟩ := (f.paired_code hp hk hb).matchNames (D₀.first (traceLabel p)).loc
  let nf : D₀.Naming (idleLabel p) := ⟨d,
    (congrArg List.Nodup hd).mp (D₀.first (traceLabel p)).once⟩
  let n := Function.update D₀.first (idleLabel p) nf
  refine ⟨n, ?_⟩
  intro g e i o hs
  change ReleasePair p g e i o at hs
  cases hs
  change Shadow (companion p) _ _ (Script.name _ (n (traceLabel p)).loc)
    (Script.name _ (n (idleLabel p)).loc)
  have ha : n (traceLabel p) = D₀.first (traceLabel p) :=
    Function.update_of_ne distinct_labels _ _
  have hb' : n (idleLabel p) = nf := Function.update_self _ _ _
  rw [ha, hb']
  exact he (gridLift (positionsOf I) emptyView)

def jointRecipes := (D).named (f.synchronized_names hp hk hb).choose

local notation "B₁" => jointRecipes f hp hk hb

theorem aligned : (B₁).Aligned (companion p) := (f.synchronized_names hp hk hb).choose_spec

theorem joint_schedule : (B₁).Schedule f.machineTime (D).capacity :=
  (D).named_schedule _ polynomial_used

theorem joint_procedures : Procedures (B₁) Pc :=
  (D).named_procedures _ fun g => (f.synchronizedPart hp hk hb g).checks

theorem joint_rule : (B₁).LocalRule f.nativeBoundary 1 :=
  (f.joint_procedures hp hk hb).local_rule (f.joint_schedule hp hk hb)

end

/-!
## A polynomial threshold for an adversary acting jointly each tick

Every hypothesis at the level of a recipe is discharged here. The
physical draw can include a latent record and can be correlated
across times. Each conditional operation acts on all struck outputs.
-/

section

open PhysicalClock

variable {B : Ports} {O : Type} [Fintype J] [DecidableEq J] [DecidableEq O] [Fintype O]

local notation "D" => jointScripts f hp hk hb
local notation "B₁" => jointRecipes f hp hk hb

theorem joint_threshold :
    0 < cap (D).slots 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∀ v : Net G₁ J LevelReduction.start B, v.Numbered → ∀ ht : v.Timed,
      ∀ read : LevelReduction.Wire B Σp → O,
      let r := depth 1 v.events.length ε
      (B₁).Overhead f.machineTime (D).capacity 1 ε r v ∧
      Fintype.card ((B₁).Occurrence r v) = ((B₁).compile r v).events.length ∧
      (B₁).JointAccuracy Pc r v ((f.joint_schedule hp hk hb).timed_compile r v ht)
        read (cap (D).slots 1) ε := by
  refine ⟨cap_pos _ _, ?_⟩
  intro ε hε v hn ht read
  exact Book.LocalRule.joint_threshold (c := Pc) (f.joint_rule hp hk hb)
    (f.aligned hp hk hb) (f.joint_schedule hp hk hb) f.machineTime_pos (D).capacity_pos
    (D).slots_pos (by decide) v (polynomial_complete v) hn ht read hε

theorem joint_uniform (v : X → Net G₁ J LevelReduction.start B)
    (hn : ∀ x, (v x).Numbered) (ht : ∀ x, (v x).Timed)
    (read : LevelReduction.Wire B Σp → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Fintype.card J) ε
    ∀ x, (B₁).Overhead f.machineTime (D).capacity 1 ε r (v x) ∧
      (B₁).JointAccuracy Pc r (v x) ((f.joint_schedule hp hk hb).timed_compile r (v x) (ht x))
        read (cap (D).slots 1) ε := by
  intro r x
  have h := (f.joint_threshold hp hk hb).2 ε hε (v x) (hn x) (ht x) read
  dsimp only at h
  rw [(hn x).count] at h
  exact ⟨h.1, h.2.2⟩

end

end

/-!
## Independent marking and adversarial faults on the thirteen-site code

The rates are fixed by a single finite circuit library. Only the
fault path is sampled independently. Within a time step the post-gate
operation can couple all outputs of the faulty locations.
-/

section

open PhysicalClock

namespace Thirteen

attribute [local instance] prime

def synchronized := frame.jointScripts positive radius Thirteen.single

def secured := frame.jointRecipes positive radius Thirteen.single

def jointRate : ℝ := cap synchronized.slots 1

theorem jointRate_pos : 0 < jointRate := cap_pos _ _

theorem ready : secured.Schedule frame.machineTime synchronized.capacity :=
  frame.joint_schedule positive radius Thirteen.single

variable {O : Type} {B : Ports} [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

theorem joint_stochastic (v : Net (polynomialAlphabet 17) J LevelReduction.start B)
    (hn : v.Numbered) (ht : v.Timed)
    (read : LevelReduction.Wire B (fieldPorts 17) → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 v.events.length ε
    0 < jointRate ∧ secured.Overhead frame.machineTime synchronized.capacity 1 ε r v ∧
    Fintype.card (secured.Occurrence r v) = (secured.compile r v).events.length ∧
    secured.JointAccuracy comparison r v (ready.timed_compile r v ht) read jointRate ε :=
  ⟨jointRate_pos, (frame.joint_threshold positive radius Thirteen.single).2 ε hε v hn ht read⟩

theorem independent_stochastic (v : Net (polynomialAlphabet 17) J LevelReduction.start B)
    (hn : v.Numbered) (ht : v.Timed)
    (read : LevelReduction.Wire B (fieldPorts 17) → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 v.events.length ε
    let clock := ready.timed_compile r v ht
    0 < jointRate ∧ secured.Overhead frame.machineTime synchronized.capacity 1 ε r v ∧
    Fintype.card (secured.Occurrence r v) = (secured.compile r v).events.length ∧
    ∀ η : ℝ, 0 ≤ η → η < jointRate →
      ∀ d : ∀ F : Finset (secured.Occurrence r v), secured.Joint r v clock F,
      let out := independent η fun F => secured.conditional comparison r v clock read F (d F)
      IsProbDist out ∧ statDist out (v.expected read) ≤ ε := by
  intro r clock
  obtain ⟨h, ho, he, ha⟩ := joint_stochastic v hn ht read hε
  exact ⟨h, ho, he, fun _ h₀ h₁ => ha.independent h₀ (h₁.le.trans (cap_le_one _ _)) h₁.le⟩

end Thirteen

end

/-!
## Timed polynomial computation ending in physical decoding

The same library implements the simulation and every operation
inside the released decoder. A larger slot alphabet accommodates
its copy and private reversible circuits.
-/

section

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp
local notation "Pc" => polynomialCoding f hp hk

local instance ou34Inst1 : Nonempty (positionsOf I).Carrier := inferInstanceAs (Nonempty I)

open PhysicalClock

local notation "D₁" => jointScripts f hp hk hb
local notation "P₁" => jointRecipes f hp hk hb

def releaseBook := (P₁).room f.physicalDecoder.net

def releaseReader := f.actualReader (D₁).slots

local notation "P₂" => releaseBook f hp hk hb
local notation "R₂" => releaseReader f hp hk hb

theorem release_rule : (P₂).LocalRule (Pc).cut 1 :=
  Book.LocalRule.room _ (c := Pc) (f.joint_rule hp hk hb)

theorem release_schedule : (P₂).Schedule f.machineTime (D₁).capacity :=
  Book.Schedule.room _ (f.joint_schedule hp hk hb)

theorem release_aligned : (P₂).Aligned (companion p) :=
  Book.Aligned.room _ (f.aligned hp hk hb)

theorem slots_pos : 1 ≤ f.readSlots (D₁).slots :=
  (D₁).slots_pos.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

variable {B : Ports} [Nonempty B] {O : Type}
    [Fintype J] [DecidableEq J] [DecidableEq O] [Fintype O]

theorem release_threshold (u : Net G₁ J LevelReduction.start B)
    (hn : u.Numbered) (ht : u.Timed) (g : LevelReduction.Wire B Σp → O)
    {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Release.volume u) ε
    ∃ ho : Release.Cost P₂ R₂ f.machineTime (D₁).capacity 1 ε r u,
      Fintype.card (Release.Occurrence P₂ R₂ r u) =
        (Release.executed P₂ R₂ r u).events.length ∧
      Release.Accuracy P₂ R₂ r u ho.timed g (cap (f.readSlots (D₁).slots) 1) ε :=
  Release.threshold P₂ R₂ (c := Pc) (f.release_rule hp hk hb) (f.polynomial_margin hp hk)
    (f.actualReader_correct hp hk _) (f.release_aligned hp hk hb) (f.release_schedule hp hk hb)
    f.machineTime_pos (D₁).capacity_pos (f.slots_pos hp hk hb) (by decide)
    u (polynomial_complete _) hn ht g hε

end

/-!
## Thirteen-site physical decoding and product fault law

Every output block is decoded on hardware and then read by
recursive majority of the final field symbols.
-/

namespace Thirteen

open PhysicalClock

attribute [local instance] prime

local instance ou35Inst1 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

def withReader := frame.releaseBook positive radius Thirteen.single

def decoder := frame.releaseReader positive radius Thirteen.single

def decoderRate : ℝ := cap (frame.readSlots synchronized.slots) 1

theorem decoderRate_pos : 0 < decoderRate := cap_pos _ _

variable {O : Type} {B : Ports} [Nonempty B] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O]

theorem readout_stochastic (u : Net (polynomialAlphabet 17) J LevelReduction.start B)
    (hn : u.Numbered) (ht : u.Timed)
    (g : LevelReduction.Wire B (fieldPorts 17) → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Release.volume u) ε
    0 < decoderRate ∧
    ∃ ho : Release.Cost withReader decoder frame.machineTime synchronized.capacity 1 ε r u,
      Fintype.card (Release.Occurrence withReader decoder r u) =
        (Release.executed withReader decoder r u).events.length ∧
      Release.Accuracy withReader decoder r u ho.timed g decoderRate ε :=
  ⟨decoderRate_pos, frame.release_threshold positive radius Thirteen.single u hn ht g hε⟩

theorem readout_independent (u : Net (polynomialAlphabet 17) J LevelReduction.start B)
    (hn : u.Numbered) (ht : u.Timed)
    (g : LevelReduction.Wire B (fieldPorts 17) → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Release.volume u) ε
    0 < decoderRate ∧
    ∃ ho : Release.Cost withReader decoder frame.machineTime synchronized.capacity 1 ε r u,
      Fintype.card (Release.Occurrence withReader decoder r u) =
        (Release.executed withReader decoder r u).events.length ∧
      ∀ η : ℝ, 0 ≤ η → η < decoderRate →
      ∀ d : ∀ F : Finset (Release.Occurrence withReader decoder r u),
        Release.Joint withReader decoder r u ho.timed F,
      let out := independent η fun F =>
        Release.conditional withReader decoder r u ho.timed g F (d F)
      IsProbDist out ∧ statDist out (u.expected g) ≤ ε := by
  intro r
  obtain ⟨h, ho, he, ha⟩ := readout_stochastic u hn ht g hε
  refine ⟨h, ho, he, ?_⟩
  intro η h₀ h₁
  exact Release.independent _ _ ha h₀ (h₁.le.trans (cap_le_one _ _)) h₁.le

end Thirteen

/-!
## Coherent noise with physical, recursive readout

Every output-processing location participates in the signed
expansion. The public rate bounds the stabilized trace-norm
deviation of each operation.
-/

section

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp
local notation "Pc" => polynomialCoding f hp hk

open SignedClock

local instance ou39Inst1 : Nonempty (positionsOf I).Carrier := inferInstanceAs (Nonempty I)

local notation "D₁" => jointScripts f hp hk hb
local notation "P₂" => releaseBook f hp hk hb
local notation "R₂" => releaseReader f hp hk hb

variable {B : Ports} [Nonempty B] {O : Type}
    [Fintype J] [DecidableEq J] [DecidableEq O] [Fintype O]

theorem release_coherent (u : Net G₁ J LevelReduction.start B)
    (hn : u.Numbered) (ht : u.Timed) (g : LevelReduction.Wire B Σp → O)
    {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Release.volume u) ε
    Release.Cost P₂ R₂ f.machineTime (D₁).capacity 1 (min (ε / 2) (1 / 2)) r u ∧
      (Release.physical P₂ R₂ r u).Numbered ∧ (Release.physical P₂ R₂ r u).Timed ∧
      Release.Coherent P₂ R₂ r u g (limit (f.readSlots (D₁).slots)) ε :=
  Release.coherent_threshold P₂ R₂ (c := Pc) (f.release_rule hp hk hb) (f.polynomial_margin hp hk)
    (f.actualReader_correct hp hk _) (f.release_schedule hp hk hb)
    f.machineTime_pos (D₁).capacity_pos (f.slots_pos hp hk hb) (by decide)
    u (polynomial_complete _) hn ht g hε

namespace Thirteen

attribute [local instance] prime
attribute [local irreducible] SignedClock.limit

local instance ou39Inst2 : Nonempty (positionsOf (Fin 13)).Carrier :=
  inferInstanceAs (Nonempty (Fin 13))

def decoderLimit : ℝ := limit (frame.readSlots synchronized.slots)

theorem readout_coherent (u : Net (polynomialAlphabet 17) J LevelReduction.start B)
    (hn : u.Numbered) (ht : u.Timed)
    (g : LevelReduction.Wire B (fieldPorts 17) → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 (Release.volume u) ε
    0 < decoderLimit ∧
    Release.Cost withReader decoder frame.machineTime synchronized.capacity 1
      (min (ε / 2) (1 / 2)) r u ∧
    (Release.physical withReader decoder r u).Numbered ∧
    (Release.physical withReader decoder r u).Timed ∧
    ∀ η : ℝ, 0 ≤ η → η < decoderLimit →
      ∀ d : PostGate (polynomialAlphabet 17) (Release.Occurrence withReader decoder r u),
        d.Within η →
        let out := Release.measured withReader decoder r u g d.after
        IsProbDist out ∧ statDist out (u.expected g) ≤ ε := by
  intro r
  obtain ⟨ho, hn, ht, h⟩ := frame.release_coherent positive radius Thirteen.single u hn ht g hε
  exact ⟨limit_pos _, ho, hn, ht, fun η hη hr d hd => h η hη hr d.after (hd.close hη)⟩

end Thirteen

end

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
