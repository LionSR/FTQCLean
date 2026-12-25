/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ProbeFaults

/-!
# Faults in the final paired tail

One replacement in the final paired tail or in the final copy network.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FinalFactoryFault

open PreparedFactory

/-!
## Located faults in the final paired factory tail

A private compiler fault can change a field-valued flag. The actual
elementary swap circuit then acts at that coordinate, potentially
leaving its scratch dirty. A fault in the elementary circuit itself
also has a one-coordinate residual. Both cases share the same coherent
first-block slice theorem.
-/

section

open FactoryProbes (lift lift_mul lift_mulVec_fiber)
open PairedReplacement (Input Output Bank Probe Lane LaneSite Spectator SpareBank splitFlags)
open ElementaryReplacement (WithWork appendScratch coordinates)
open AddressedFaultSupport

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "Word" => FactoryProbes.Word I p
local notation "Work" => WithWork R I p
local notation "Residue" => (Word × Word) × Word
local notation "Words" => Word × Residue
local notation "Rest" => Spectator R I p
local notation "Basis" => ElementarySwap.Basis I p
local notation "Sys" => (fun _ : ElementarySwap.Site I => ZMod p)

local instance finalDecEqWord : DecidableEq Word := inferInstance
local instance finalDecEqProbe : DecidableEq (Probe I p) := inferInstance
local instance finalDecEqLive : DecidableEq (PairedReplacement.Live R I p) := inferInstance
local instance finalDecEqInput : DecidableEq (Input R I p) := inferInstance
local instance finalDecEqBank : DecidableEq (Bank I p) := inferInstance
local instance finalDecEqOutput : DecidableEq (Output R I p) := inferInstance
local instance finalDecEqWork : DecidableEq Work := inferInstance
local instance finalDecEqSpare : DecidableEq (SpareBank I p) := inferInstance
local instance finalDecEqRest : DecidableEq Rest := inferInstance
local instance finalFintypeLaneSite : Fintype (LaneSite I p) := inferInstance

local instance finalFintypeLaneNonflag :
    Fintype {x : LaneSite I p // x ≠ PrivateRejectionFlags.flagSite p} := inferInstance

local instance finalFintypeSpare : Fintype (SpareBank I p) := inferInstance
local instance finalFintypeRest : Fintype Rest := inferInstance

/-- Identify the four addressed output words with their physical swap-grid sites. -/
def wires : Words ≃ Basis where
  toFun a := ElementarySwap.withScratch p (FlaggedCoupling.pack p a.2.1.1 a.1 a.2.1.2) a.2.2
  invFun t := (fun i => t (i, some .data),
    ((fun i => t (i, some .reject), fun i => t (i, some .target)), fun i => t (i, none)))
  left_inv _ := rfl
  right_inv t := funext fun ⟨i, s⟩ => by
    rcases s with _ | s
    · rfl
    · cases s <;> rfl

/-- Separate the four physically addressed words from the untouched
reference, original probe pair, and private nonflag workspace. -/
def registers : Work ≃ Words × Rest where
  toFun x :=
    let a := PairedReplacement.layout p x.1
    ((fun i => a.2 (i, .data),
      ((fun i => a.2 (i, .reject), fun i => a.2 (i, .target)), x.2)), a.1)
  invFun x := ((PairedReplacement.layout p).symm
    (x.2, FlaggedCoupling.pack p x.1.2.1.1 x.1.1 x.1.2.1.2), x.1.2.2)
  left_inv x := by
    have h := (PairedReplacement.layout (R := R) p).symm_apply_apply x.1
    change ((PairedReplacement.layout p).symm _, x.2) = x
    rw [show FlaggedCoupling.pack p (fun i => (PairedReplacement.layout p x.1).2 (i, .reject))
      (fun i => (PairedReplacement.layout p x.1).2 (i, .data))
      (fun i => (PairedReplacement.layout p x.1).2 (i, .target)) =
      (PairedReplacement.layout p x.1).2 from by
        funext ⟨i, s⟩
        cases s <;> rfl, h]
  right_inv x := by
    rcases x with ⟨⟨a, ⟨⟨f, v⟩, w⟩⟩, s⟩
    change ((fun i => (PairedReplacement.layout p ((PairedReplacement.layout p).symm
      (s, FlaggedCoupling.pack p f a v))).2 (i, .data), _), _) = _
    simp only [Equiv.apply_symm_apply]
    rfl

/-- Embed a physical replacement-grid matrix without acting on the remaining registers. -/
noncomputable def workOp (E : Matrix Basis Basis ℂ) : Matrix Work Work ℂ :=
  lift (E.submatrix (wires p) (wires p)) (registers p) (registers p)

omit [Fintype R] in
/-- Entry of the common addressed grid operator in the physical output
layout, with the reference and all nonflag probe workspace carried. -/
theorem workOp_apply (E : Matrix Basis Basis ℂ) (y x : Work) :
    workOp p E y x =
      E (ElementarySwap.withScratch p (PairedReplacement.layout p y.1).2 y.2)
        (ElementarySwap.withScratch p (PairedReplacement.layout p x.1).2 x.2) *
      (1 : Matrix Rest Rest ℂ) (PairedReplacement.layout p y.1).1
        (PairedReplacement.layout p x.1).1 := by
  rw [workOp, lift, Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.submatrix_apply]
  rfl

/-- The addressed work embedding preserves chronological composition. -/
theorem workOp_mul (E F : Matrix Basis Basis ℂ) :
    workOp p (R := R) (E * F) = workOp p E * workOp p F := by
  unfold workOp
  rw [← lift_mul, Matrix.submatrix_mul_equiv]

/-- Read the actual final flag word in the computational basis. -/
noncomputable def projectReport (f : Word) : Matrix Work Work ℂ :=
  Matrix.diagonal fun x => if PairedReplacement.flags p x.1.2 = f then 1 else 0

private noncomputable def byBank (B : Matrix (Bank I p) (Bank I p) ℂ) :
    Matrix (Output R I p) (Input R I p) ℂ :=
  (((1 : Matrix (Input R I p) (Input R I p) ℂ) ⊗ₖ B) *
    Matrix.basisInclusion (PairedReplacement.allocateBank p)) * PairedReplacement.copyColumns p R

private theorem byBank_entry (B : Matrix (Bank I p) (Bank I p) ℂ)
    (y : Output R I p) (x : Input R I p) :
    byBank p B y x =
      if y.1 = x then B y.2 (fun _ => PrivateRejectionFlags.cleanLane p x.2) else 0 := by
  rw [byBank, PairedReplacement.copyColumns_eq, Matrix.mul_basisInclusion_apply,
    Matrix.mul_basisInclusion_apply, Matrix.kronecker_apply]
  change (1 : Matrix (Input R I p) (Input R I p) ℂ) y.1 x *
    B y.2 (fun _ => PrivateRejectionFlags.cleanLane p x.2) = _
  rw [Matrix.one_apply]
  by_cases hy : y.1 = x <;> simp [hy]

/-- A coherent earlier tail input whose first block is independent
of the other registers. The spare block may be entangled with the
reference and the paired probes. -/
def inputKet (a : Word → ℂ) (η : R → Probe I p → Word → ℂ) (x : Input R I p) : ℂ :=
  a x.1.1.2 * η x.1.1.1 x.2 x.1.2

private def workKet (a : Word → ℂ) (η : Residue → Rest → ℂ) (x : Work) : ℂ :=
  a (registers p x).1.1 * η (registers p x).1.2 (registers p x).2

private noncomputable def compiledWeight (B : Matrix (Bank I p) (Bank I p) ℂ)
    (η : R → Probe I p → Word → ℂ) (v : Residue) (s : Rest) : ℂ :=
  if v.2 = 0 then
    B ((splitFlags p).symm (s.2, v.1.1)) (fun _ => PrivateRejectionFlags.cleanLane p s.1.2) *
      η s.1.1 s.1.2 v.1.2 else 0

private theorem preparedKet (B : Matrix (Bank I p) (Bank I p) ℂ)
    (a : Word → ℂ) (η : R → Probe I p → Word → ℂ) :
    (Matrix.basisInclusion (appendScratch p) * byBank p B) *ᵥ inputKet p a η =
      workKet p a (compiledWeight p B η) := by
  classical
  funext ⟨z, w⟩
  obtain ⟨⟨⟨⟨r, x⟩, v⟩, raw⟩, bank⟩ := z
  let z : Output R I p := ((((r, x), v), raw), bank)
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Finset.sum_eq_single z]
  · change (if (z, w) = (z, 0) then (1 : ℂ) else 0) * _ = _
    change _ = a x * (if w = 0 then
      B ((splitFlags p).symm (splitFlags p bank))
        (fun _ => PrivateRejectionFlags.cleanLane p raw) * η r raw v else 0)
    rw [Equiv.symm_apply_apply]
    by_cases hw : w = 0
    · simp only [hw, ite_true, one_mul]
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single z.1]
      · rw [byBank_entry, ite_eq_left rfl]
        change _ * (a x * η r raw v) = _
        ring
      · intro t _ ht
        rw [byBank_entry, ite_eq_right ht.symm, zero_mul]
      · exact fun hn => (hn (Finset.mem_univ _)).elim
    · simp [hw]
  · intro t _ ht
    change (if (z, w) = (t, 0) then (1 : ℂ) else 0) * _ = 0
    rw [ite_eq_right (fun he => ht (congrArg Prod.fst he).symm), zero_mul]
  · exact fun hn => (hn (Finset.mem_univ _)).elim

private noncomputable def firstOperator (E : Matrix Basis Basis ℂ)
    (η : Residue → Rest → ℂ) (out : Residue) (s : Rest) : Matrix Word Word ℂ :=
  Matrix.of fun x u => ∑ v : Residue, E (wires p (x, out)) (wires p (u, v)) * η v s

omit [Fintype R] [DecidableEq R] in
private theorem firstOperator_supported (j : I) (E : Matrix Basis Basis ℂ)
    (hE : E ∈ ManyBody.supportedOperators Sys (ElementarySwap.cell j))
    (η : Residue → Rest → ℂ) (out : Residue) (s : Rest) :
    ManyBody.IsSupportedOn (firstOperator p E η out s) {j} := by
  constructor
  · intro x u ⟨i, hi, hne⟩
    have hport : (i, some FlaggedCoupling.Port.data) ∉ ElementarySwap.cell j :=
      fun h => hi (Finset.mem_singleton.mpr ((ElementarySwap.mem_cell _ _).mp h))
    change (∑ v : Residue, _ * η v s) = 0
    apply Finset.sum_eq_zero
    intro v _
    rw [ManyBody.apply_eq_zero_of_mem_supportedOperators hE hport hne, zero_mul]
  · intro x u x' u' hxx huu hxu hxu'
    change (∑ v : Residue, _ * η v s) = ∑ v : Residue, _ * η v s
    apply Finset.sum_congr rfl
    intro v _
    apply congrArg (· * η v s)
    apply ManyBody.IsSupportedOn.apply_eq (ManyBody.mem_supportedOperators_iff.mp hE)
    · rintro ⟨i, port⟩ hi
      have hij := (ElementarySwap.mem_cell j (i, port)).mp hi
      rcases port with _ | port
      · rfl
      · cases port <;> first | rfl | exact hxx i (Finset.mem_singleton.mpr hij)
    · rintro ⟨i, port⟩ hi
      have hij := (ElementarySwap.mem_cell j (i, port)).mp hi
      rcases port with _ | port
      · rfl
      · cases port <;> first | rfl | exact huu i (Finset.mem_singleton.mpr hij)
    · rintro ⟨i, port⟩ hi
      have hin : i ∉ ({j} : Finset I) := fun h =>
        hi ((ElementarySwap.mem_cell _ _).mpr (Finset.mem_singleton.mp h))
      rcases port with _ | port
      · rfl
      · cases port <;> first | rfl | exact ⟨fun _ => hxu' i hin, fun _ => hxu i hin⟩

/-- The actual final flag and scratch registers are zero off the charged coordinate. -/
def flagScratchZeroOutside (j : I) (out : Residue) : Prop :=
  ∀ i ≠ j, out.1.1 i = 0 ∧ out.2 i = 0

omit [Fintype R] [DecidableEq R] in
private theorem firstOperator_outside (j : I) (E : Matrix Basis Basis ℂ)
    (hE : E ∈ ManyBody.supportedOperators Sys (ElementarySwap.cell j))
    (η : Residue → Rest → ℂ) (out : Residue) (s : Rest)
    (hη : ∀ v s, η v s ≠ 0 → v.2 = 0 ∧ ∀ i ≠ j, v.1.1 i = 0)
    (hout : ¬ flagScratchZeroOutside p j out) :
    firstOperator p E η out s = 0 := by
  classical
  unfold flagScratchZeroOutside at hout
  push Not at hout
  obtain ⟨i, hi, hbad⟩ := hout
  apply Matrix.ext
  intro x u
  change (∑ v : Residue, _ * η v s) = 0
  apply Finset.sum_eq_zero
  intro v _
  by_cases hw : η v s = 0
  · rw [hw, mul_zero]
  · obtain ⟨hz, hf⟩ := hη v s hw
    by_cases hf' : out.1.1 i = 0
    · have hport : (i, none) ∉ ElementarySwap.cell j :=
        fun hm => hi ((ElementarySwap.mem_cell _ _).mp hm)
      have he : wires p (x, out) (i, none) ≠ wires p (u, v) (i, none) :=
        fun he => hbad hf' (he.trans (congrFun hz i))
      rw [ManyBody.apply_eq_zero_of_mem_supportedOperators hE hport he, zero_mul]
    · have hport : (i, some FlaggedCoupling.Port.reject) ∉ ElementarySwap.cell j :=
        fun hm => hi ((ElementarySwap.mem_cell _ _).mp hm)
      have he : wires p (x, out) (i, some .reject) ≠ wires p (u, v) (i, some .reject) :=
        fun he => hf' (he.trans (hf i hi))
      rw [ManyBody.apply_eq_zero_of_mem_supportedOperators hE hport he, zero_mul]

/-- The first-block slice fixes the physical output flag word, the
spare and scratch words, both probes, the live reference and workspace. -/
def outputSlice (φ : Work → ℂ) (out : Residue) (s : Rest) (x : Word) : ℂ :=
  φ ((registers p).symm ((x, out), s))

private theorem workOp_slice (E : Matrix Basis Basis ℂ) (a : Word → ℂ)
    (η : Residue → Rest → ℂ) (out : Residue) (s : Rest) :
    outputSlice p (workOp p E *ᵥ workKet p a η) out s =
      firstOperator p E η out s *ᵥ a := by
  funext x
  rw [outputSlice, workOp, lift_mulVec_fiber, Equiv.apply_symm_apply]
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [firstOperator, Matrix.of_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  rw [Matrix.submatrix_apply, workKet, Equiv.apply_symm_apply]
  ring

private noncomputable def localProgram (j : I) : Matrix Basis Basis ℂ :=
  eval ((ElementarySwap.cellSteps p j).map (ElementarySwap.GateSpec.addressed p))

private theorem localProgram_supported (j : I) :
    localProgram p j ∈ ManyBody.supportedOperators Sys (ElementarySwap.cell j) := by
  have h : ∀ gs : List (Gate Sys), (∀ g ∈ gs, g.ports ⊆ ElementarySwap.cell j) →
      eval gs ∈ ManyBody.supportedOperators Sys (ElementarySwap.cell j) := by
    intro gs
    induction gs with
    | nil =>
      intro _
      exact one_mem _
    | cons g gs ih =>
      intro hs
      exact mul_mem (ih (fun a ha => hs a (List.mem_cons_of_mem _ ha)))
        (ManyBody.supportedOperators_mono (hs g List.mem_cons_self) g.supported)
  apply h
  intro g hg
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  exact ElementarySwap.cellSteps_ports p j a ha

private theorem schedule_eq_cell (j : I) (u : Words)
    (hz : u.2.2 = 0) (hf : ∀ i ≠ j, u.2.1.1 i = 0) :
    ElementarySwap.schedulePerm p (ElementarySwap.steps p (coordinates I)) (wires p u) =
      ElementarySwap.schedulePerm p (ElementarySwap.cellSteps p j) (wires p u) := by
  classical
  funext ⟨i, port⟩
  have hn : (coordinates I).Nodup := Finset.nodup_toList _
  have hi : i ∈ coordinates I := by simp [coordinates]
  rw [ElementarySwap.steps_at p _ hn, ElementarySwap.cellSteps_at, ite_eq_left hi]
  by_cases hij : i = j
  · rw [ite_eq_left hij]
  · rw [ite_eq_right hij]
    exact ElementarySwap.cellImage_zero_flag p (fun t => wires p u (i, t))
      (hf i hij) (congrFun hz i) port

private theorem eval_on_local_flags (j : I) (a : Word → ℂ) (η : Residue → Rest → ℂ)
    (hη : ∀ v s, η v s ≠ 0 → v.2 = 0 ∧ ∀ i ≠ j, v.1.1 i = 0) :
    workOp p (eval (ElementarySwap.addressedSteps p (coordinates I))) *ᵥ workKet p a η =
      workOp p (localProgram p j) *ᵥ workKet p a η := by
  funext x
  rw [workOp, workOp, lift_mulVec_fiber, lift_mulVec_fiber]
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro u _
  simp only [workKet, Equiv.apply_symm_apply]
  by_cases hu : η u.2 (registers p x).2 = 0
  · simp [hu]
  · obtain ⟨hz, hf⟩ := hη u.2 _ hu
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, ElementarySwap.addressedSteps,
      localProgram, ElementarySwap.eval_schedule, ElementarySwap.eval_schedule,
      Qudit.permMatrix_apply, Qudit.permMatrix_apply, schedule_eq_cell p j u hz hf]

/-- An addressed internal gate of one final paired predicate lane. -/
structure PredicateCut (C D : Set Word) where
  before : List (FeedbackGate (LaneSite I p) p)
  gate : FeedbackGate (LaneSite I p) p
  after : List (FeedbackGate (LaneSite I p) p)
  cut : PairedReplacement.laneSchedule p C D = before ++ gate :: after
  replacement : Matrix (Lane I p) (Lane I p) ℂ
  support : replacement ∈ ManyBody.supportedOperators (fun _ : LaneSite I p => ZMod p)
    gate.addressed.ports

/-- An addressed gate of the elementary replacement circuit. -/
structure SwapCut where
  before : List (Gate Sys)
  gate : Gate Sys
  after : List (Gate Sys)
  cut : ElementarySwap.addressedSteps p (coordinates I) = before ++ gate :: after
  replacement : Matrix Basis Basis ℂ
  support : replacement ∈ ManyBody.supportedOperators Sys gate.ports

/-- The two alternative single-location fault classes in the final tail. -/
inductive Fault (C D : Set Word) where
  | predicate (j : I) (loc : PredicateCut p C D)
  | swap (loc : SwapCut (I := I) p)

/-- The affected coordinate is the selected predicate lane, or a cell
containing the declared ports of the selected elementary gate. -/
def Fault.onCoordinate {C D : Set Word} (fault : Fault p C D) (i : I) : Prop :=
  match fault with
  | .predicate j _ => i = j
  | .swap loc => loc.gate.ports ⊆ ElementarySwap.cell i

/-- The physical private bank with exactly one compiler gate replaced. -/
noncomputable def predicateWithFault (C D : Set Word) (j : I)
    (loc : PredicateCut p C D) : Matrix (Bank I p) (Bank I p) ℂ :=
  Matrix.piKronecker fun i =>
    if i = j then
      eval (loc.after.map FeedbackGate.addressed) * loc.replacement *
        eval (loc.before.map FeedbackGate.addressed)
    else eval ((PairedReplacement.laneSchedule p C D).map FeedbackGate.addressed)

omit [DecidableEq I] in
private theorem flags_finishedLane (C D : Set Word) (raw : Probe I p) :
    PairedReplacement.finishedLane p C D raw (PrivateRejectionFlags.flagSite p) =
      PairedReplacement.reject p C D raw := rfl

private theorem idealBank_off (C D : Set Word) (raw : Probe I p)
    (hraw : PairedReplacement.reject p C D raw = 0) (b : Bank I p)
    (hb : PairedReplacement.predicateBank p C D b
      (fun _ => PrivateRejectionFlags.cleanLane p raw) ≠ 0) :
    PairedReplacement.flags p b = 0 := by
  rw [PairedReplacement.predicateBank_entry] at hb
  have he : b = fun _ => PairedReplacement.finishedLane p C D raw := by
    by_contra hh
    exact hb (ite_eq_right hh)
  subst b
  funext i
  exact (flags_finishedLane p C D raw).trans hraw

private theorem faultyBank_off (C D : Set Word) (j : I) (loc : PredicateCut p C D)
    (raw : Probe I p) (hraw : PairedReplacement.reject p C D raw = 0) (b : Bank I p)
    (hb : predicateWithFault p C D j loc b
      (fun _ => PrivateRejectionFlags.cleanLane p raw) ≠ 0) :
    ∀ i ≠ j, PairedReplacement.flags p b i = 0 := by
  classical
  intro i hi
  by_contra hf
  have hne : b i ≠ PairedReplacement.finishedLane p C D raw := by
    intro he
    exact hf (show b i (PrivateRejectionFlags.flagSite p) = 0 by
      rw [he, flags_finishedLane, hraw])
  apply hb
  rw [predicateWithFault, Matrix.piKronecker_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [ite_eq_right hi, FeedbackGate.eval_addressed, Qudit.permMatrix_apply,
    PairedReplacement.lane_ideal, ite_eq_right hne]

omit [Fintype R] [DecidableEq R] in
private theorem compiledWeight_local (C D : Set Word) (j : I)
    (B : Matrix (Bank I p) (Bank I p) ℂ)
    (hB : ∀ raw b, PairedReplacement.reject p C D raw = 0 →
      B b (fun _ => PrivateRejectionFlags.cleanLane p raw) ≠ 0 →
      ∀ i ≠ j, PairedReplacement.flags p b i = 0)
    (η : R → Probe I p → Word → ℂ)
    (hη : ∀ r raw v, η r raw v ≠ 0 → PairedReplacement.reject p C D raw = 0) :
    ∀ v s, compiledWeight p B η v s ≠ 0 → v.2 = 0 ∧ ∀ i ≠ j, v.1.1 i = 0 := by
  classical
  intro v s hw
  by_cases hz : v.2 = 0
  · refine ⟨hz, ?_⟩
    rw [compiledWeight, ite_eq_left hz, mul_ne_zero_iff] at hw
    have hf := hB s.1.2 _ (hη _ _ _ hw.2) hw.1
    change ∀ i ≠ j, (splitFlags p ((splitFlags p).symm (s.2, v.1.1))).2 i = 0 at hf
    rwa [Equiv.apply_symm_apply] at hf
  · exact (hw (ite_eq_right hz)).elim

private noncomputable def selectedBank (C D : Set Word) : Fault p C D → Matrix (Bank I p)
    (Bank I p) ℂ
  | .predicate j loc => predicateWithFault p C D j loc
  | .swap _ => PairedReplacement.predicateBank p C D

private noncomputable def selectedProgram (C D : Set Word) : Fault p C D → Matrix Basis Basis ℂ
  | .predicate _ _ => eval (ElementarySwap.addressedSteps p (coordinates I))
  | .swap loc => eval loc.after * loc.replacement * eval loc.before

private noncomputable def unrecorded (C D : Set Word) (fault : Fault p C D) :
    Matrix Work (Input R I p) ℂ :=
  workOp p (selectedProgram p C D fault) *
    (Matrix.basisInclusion (appendScratch p) * byBank p (selectedBank p C D fault))

/-- Select the actual final flags after the faulty computation and
elementary replacement, keeping the other outputs including scratch. -/
noncomputable def branch (C D : Set Word) (fault : Fault p C D) (f : Word) :
    Matrix Work (Input R I p) ℂ :=
  projectReport p f * unrecorded p C D fault

/-- Install a physical swap program on the first, spare, flag and
scratch wires. The projective report, paired predicate and entire
generated bank are the same as in the factory. -/
noncomputable def swapBranchWithProgram (C D : Set Word) (V : Matrix Basis Basis ℂ)
    (f : Word) : Matrix Work (Input R I p) ℂ :=
  projectReport p f * (workOp p V *
    (Matrix.basisInclusion (appendScratch p) * byBank p (PairedReplacement.predicateBank p C D)))

theorem branch_swap_eq_program (C D : Set Word) (loc : SwapCut (I := I) p) (f : Word) :
    branch (R := R) p C D (.swap loc) f =
      swapBranchWithProgram p C D (eval loc.after * loc.replacement * eval loc.before) f := rfl

/-- Run a physical program on the allocated paired bank. The existing
copy, scratch attachment, selection and final flag report are retained. -/
noncomputable def predicateBranchWithProgram (B : Matrix (Bank I p) (Bank I p) ℂ)
    (f : Word) : Matrix Work (Input R I p) ℂ :=
  projectReport p f *
    (workOp p (eval (ElementarySwap.addressedSteps p (coordinates I))) *
      (Matrix.basisInclusion (appendScratch p) * byBank p B))

theorem branch_predicate_eq_program (C D : Set Word) (j : I) (loc : PredicateCut p C D)
    (f : Word) : branch (R := R) p C D (.predicate j loc) f =
      predicateBranchWithProgram p (predicateWithFault p C D j loc) f := rfl

private theorem local_factor (C D : Set Word) (fault : Fault p C D) (a : Word → ℂ)
    (η : R → Probe I p → Word → ℂ)
    (hη : ∀ r raw v, η r raw v ≠ 0 → PairedReplacement.reject p C D raw = 0) :
    ∃ (j : I) (E : Matrix Basis Basis ℂ), fault.onCoordinate p j ∧
      E ∈ ManyBody.supportedOperators Sys (ElementarySwap.cell j) ∧
      unrecorded p C D fault *ᵥ inputKet p a η =
        workOp p E *ᵥ workKet p a (compiledWeight p (selectedBank p C D fault) η) ∧
      ∀ v s, compiledWeight p (selectedBank p C D fault) η v s ≠ 0 →
        v.2 = 0 ∧ ∀ i ≠ j, v.1.1 i = 0 := by
  rw [unrecorded, ← Matrix.mulVec_mulVec, preparedKet]
  cases fault with
  | predicate j loc =>
    have hlocal := compiledWeight_local p C D j (predicateWithFault p C D j loc)
      (fun raw b hraw hb => faultyBank_off p C D j loc raw hraw b hb) η hη
    exact ⟨j, localProgram p j, rfl, localProgram_supported p j,
      eval_on_local_flags p j a _ hlocal, hlocal⟩
  | swap loc =>
    obtain ⟨j, _, hports, E, hE, heq⟩ := ElementarySwap.replace_one_elementary p
      (coordinates I) loc.before loc.after loc.gate loc.cut loc.replacement loc.support
    have hlocal := compiledWeight_local p C D j (PairedReplacement.predicateBank p C D)
      (fun raw b hraw hb i _ => congrFun (idealBank_off p C D raw hraw b hb) i) η hη
    refine ⟨j, E * localProgram p j, hports, mul_mem hE (localProgram_supported p j), ?_, hlocal⟩
    rw [selectedProgram, heq, workOp_mul, ← Matrix.mulVec_mulVec, workOp_mul,
      ← Matrix.mulVec_mulVec]
    simp only [selectedBank]
    rw [eval_on_local_flags p j a _ hlocal]

/-- A single internal predicate or elementary replacement fault leaves
a one-site operator on the physical first output. The same site works
for every flag report, including a nonbinary changed flag, and every
fixed record of the other registers. No branch is normalized. -/
theorem branch_outputSlice (C D : Set Word) (fault : Fault p C D) (a : Word → ℂ)
    (η : R → Probe I p → Word → ℂ)
    (hη : ∀ r raw v, η r raw v ≠ 0 → PairedReplacement.reject p C D raw = 0) :
    ∃ j, fault.onCoordinate p j ∧
      ∀ f out s, ∃ M : Matrix Word Word ℂ, ManyBody.IsSupportedOn M {j} ∧
        outputSlice p (branch p C D fault f *ᵥ inputKet p a η) out s = M *ᵥ a ∧
        (¬ flagScratchZeroOutside p j out → M = 0) := by
  classical
  obtain ⟨j, E, hj, hE, hloc, hlocal⟩ := local_factor p C D fault a η hη
  refine ⟨j, hj, fun f out s => ?_⟩
  let φ : Work → ℂ :=
    workOp p E *ᵥ workKet p a (compiledWeight p (selectedBank p C D fault) η)
  have hreport : outputSlice p (projectReport p f *ᵥ φ) out s =
      if out.1.1 = f then outputSlice p φ out s else 0 := by
    funext x
    rw [outputSlice, projectReport, Matrix.mulVec_diagonal]
    have hflags : PairedReplacement.flags p ((registers p).symm ((x, out), s)).1.2 = out.1.1 :=
      congrArg (fun t => t.1.2.1.1) ((registers (R := R) p).apply_symm_apply ((x, out), s))
    rw [hflags]
    by_cases h : out.1.1 = f
    · rw [ite_eq_left h, one_mul]
      simp [h, outputSlice]
    · rw [ite_eq_right h, zero_mul]
      simp [h]
  rw [branch, ← Matrix.mulVec_mulVec, hloc, hreport]
  by_cases hf : out.1.1 = f
  · rw [ite_eq_left hf, workOp_slice]
    exact ⟨_, firstOperator_supported p j E hE _ _ _, rfl,
      firstOperator_outside p j E hE _ _ _ hlocal⟩
  · rw [ite_eq_right hf]
    exact ⟨0, ManyBody.IsSupportedOn.zero _, (Matrix.zero_mulVec _).symm, fun _ => rfl⟩

/-- The common physical embedding of the ideal elementary schedule
agrees with the earlier factory interface, on all input flag words. -/
theorem swapColumns_factor :
    ElementaryReplacement.swapColumns p R =
      workOp p (eval (ElementarySwap.addressedSteps p (coordinates I))) *
        Matrix.basisInclusion (appendScratch p) := by
  apply Matrix.ext
  intro y x
  rw [Matrix.mul_basisInclusion_apply, workOp, lift, Matrix.submatrix_apply,
    Matrix.kronecker_apply, Matrix.submatrix_apply, ElementaryReplacement.swapColumns,
    Matrix.kronecker_apply]
  exact mul_comm (G := ℂ) _ _

/-- Pass an actual rectangular compiler result to the physical scratch,
selection and report instrument. -/
noncomputable def predicateBranchWithColumns (A : Matrix (Output R I p) (Input R I p) ℂ)
    (f : Word) : Matrix Work (Input R I p) ℂ :=
  projectReport p f * (ElementaryReplacement.swapColumns p R * A)

/-- The rectangular interface agrees with supplying a full-bank program
at the existing allocation boundary. -/
theorem predicateBranchWithColumns_bank (B : Matrix (Bank I p) (Bank I p) ℂ) (f : Word) :
    predicateBranchWithColumns (R := R) p
      ((((1 : Matrix (Input R I p) (Input R I p) ℂ) ⊗ₖ B) *
        Matrix.basisInclusion (PairedReplacement.allocateBank p)) *
          PairedReplacement.copyColumns p R) f = predicateBranchWithProgram p B f := by
  simp only [predicateBranchWithColumns, predicateBranchWithProgram, byBank, swapColumns_factor,
    Matrix.mul_assoc]

/-- The published probe circuit followed by the faulted physical final
tail, with the actual final report recorded after the swap. -/
noncomputable def factoryBranch (α : Word) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (fault : Fault p (zeroLabelCode α h₀ d : Set Word) (reedSolomon α (2 * d + 1) : Set Word))
    (f : Word) : Matrix (TailOutput R I p) R ℂ :=
  branch p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) fault f *
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

/-- Ideal earlier resources supply the separated zero-label first ket
and an admissible coherent payload to the final-tail theorem. This
gives weight at most one on the retained block for every report. -/
theorem factoryBranch_outputSlice (α : Word) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (fault : Fault p (zeroLabelCode α h₀ d : Set Word) (reedSolomon α (2 * d + 1) : Set Word))
    (ψ : R → ℂ) :
    ∃ j, fault.onCoordinate p j ∧
      ∀ f out s, ∃ M : Matrix Word Word ℂ, ManyBody.IsSupportedOn M {j} ∧
        outputSlice p (factoryBranch p α ha h₀ e fault f *ᵥ ψ) out s =
          M *ᵥ syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup ∧
        (¬ flagScratchZeroOutside p j out → M = 0) := by
  classical
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
  let η : TailReference R I p → Probe I p → Word → ℂ := fun r raw v =>
    ψ r.1.1 * syndromeTarget C (fun i => raw (false, i)) *
      syndromeTarget D (fun i => raw (true, i)) * FactoryProbes.probeProfile p C 0 r.1.2 r.2 *
      syndromeTarget C v
  have ht : tailKet p α h₀ d 0 ψ = inputKet p (syndromeTarget C) η := by
    funext ⟨⟨⟨r, x⟩, v⟩, raw⟩
    change ψ r.1.1 * syndromeTarget C x * syndromeTarget C (fun i => raw (false, i)) *
        syndromeTarget D (fun i => raw (true, i)) * FactoryProbes.probeProfile p C 0 r.1.2 r.2 *
        syndromeTarget C v = syndromeTarget C x * η r raw v
    dsimp only [η]
    ring
  have hz : syndromeTarget C 0 ≠ 0 := by
    rw [syndromeTarget, ite_eq_left C.zero_mem, syndromeAmplitude]
    have hcard : (0 : ℝ) < Nat.card C := by
      exact_mod_cast Nat.card_pos (α := C)
    exact_mod_cast inv_ne_zero (Real.sqrt_pos.2 hcard).ne'
  have hη : ∀ r raw v, η r raw v ≠ 0 →
      PairedReplacement.reject p (C : Set Word) (D : Set Word) raw = 0 := by
    intro r raw v hn
    apply tailKet_accepts p α h₀ 0 ψ (⟨⟨⟨r, 0⟩, v⟩, raw⟩ : TailInput R I p)
    rw [ht]
    exact mul_ne_zero hz hn
  obtain ⟨j, hj, hslice⟩ := branch_outputSlice p (C : Set Word) (D : Set Word) fault
    (syndromeTarget C) η hη
  refine ⟨j, hj, fun f out s => ?_⟩
  rw [factoryBranch, ← Matrix.mulVec_mulVec, nativeTailInput_mulVec p α ha h₀ e hm, ht]
  exact hslice f out s

end

/-!
## One replacement in the final physical copy network

The paired predicates see two labelled probe words. A copy fault can
reach all copies of one labelled dit, including the original probe.
Every nonzero raw summand from a valid input pair therefore differs
from that same pair at at most one shared lattice coordinate. The
actual private flags stay zero and the elementary replacement is the
identity on both data blocks.
-/

section

open PairedReplacement (Input Output Live Probe Bank)
open ElementaryReplacement (WithWork appendScratch)
open FactoryProbes (lift lift_mulVec)
open RepeatedExtraction (addressedExtraction extractionGate faultColumns faultColumns_support)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "CodeWord" => FactoryProbes.Word I p
local notation "Raw" => I → Probe I p
local notation "CopyBasis" => RepeatedExtraction.Basis (Bool × I) I p
local notation "CopySite" => RepeatedExtraction.Site (Bool × I) I

local instance finalCopyDecEqWord : DecidableEq CodeWord := inferInstance
local instance finalCopyDecEqProbe : DecidableEq (Probe I p) := inferInstance
local instance finalCopyDecEqLive : DecidableEq (Live R I p) := inferInstance
local instance finalCopyDecEqInput : DecidableEq (Input R I p) := inferInstance
local instance finalCopyDecEqBank : DecidableEq (Bank I p) := inferInstance
local instance finalCopyDecEqOutput : DecidableEq (Output R I p) := inferInstance
local instance finalCopyDecEqWork : DecidableEq (WithWork R I p) := inferInstance

/-- A cut at a labelled final probe copy SUM, with arbitrary replacement
on its addressed source and resident ports. -/
structure CopyCut where
  before : List (I × (Bool × I))
  visit : I × (Bool × I)
  after : List (I × (Bool × I))
  cut : PairedReplacement.visits I = before ++ visit :: after
  replacement : Matrix CopyBasis CopyBasis ℂ
  support : replacement ∈ ManyBody.supportedOperators (fun _ : CopySite => ZMod p)
    (FeedbackGate.addressed (extractionGate (p := p) visit)).ports

/-- Both words already belong to their respective probe codes. -/
def validPair (C D : Set CodeWord) (w : Probe I p) : Prop :=
  (fun i => w (false, i)) ∈ C ∧ (fun i => w (true, i)) ∈ D

omit [DecidableEq I] in
private theorem reject_zero_of_same_outside (C D : Set CodeWord) (u v : Probe I p) (j : I)
    (hu : validPair p C D u) (hv : ∀ t : Bool × I, t.2 ≠ j → u t = v t) :
    PairedReplacement.reject p C D v = 0 := by
  classical
  have hη : PairedReplacement.packProbe p (fun i => v (false, i)) (fun i => v (true, i)) = v := by
    funext ⟨b, i⟩
    cases b <;> rfl
  rw [← hη]
  apply (PairedReplacement.reject_pack p C D _ _).mpr
  apply (PairedProbe.near_iff_shared_support C D 1 _ _).mpr
  refine ⟨_, hu.1, _, hu.2, {j}, by simp, fun i hi => ⟨?_, ?_⟩⟩
  · exact hv (false, i) (by simpa using hi)
  · exact hv (true, i) (by simpa using hi)

private theorem copies_agree (loc : CopyCut (I := I) p) (v : Probe I p × Raw) (x : Probe I p)
    (hv : faultColumns loc.before loc.after loc.replacement v x ≠ 0)
    (t : CopySite) (ht : t.2 ≠ loc.visit.2) :
    RepeatedExtraction.wordBasis.symm v t =
      RepeatedExtraction.wordBasis.symm (x, fun _ => x) t :=
  faultColumns_support loc.before loc.after loc.visit
    (loc.cut ▸ Finset.nodup_toList _) (loc.cut ▸ fun _ => by simp [PairedReplacement.visits])
    loc.replacement loc.support v x hv t ht

/-- The output columns of the physical pair-copy circuit with one faulty gate. -/
noncomputable def copyColumnsWithFault (loc : CopyCut (I := I) p) :
    Matrix (Input R I p × Raw) (Input R I p) ℂ :=
  Matrix.of fun y x => (1 : Matrix (Live R I p) (Live R I p) ℂ) y.1.1 x.1 *
    faultColumns loc.before loc.after loc.replacement (y.1.2, y.2) x.2

/-- Actual copy fault followed by the ideal addressed paired predicate
bank. Allocation of the predicate work follows the physical copies. -/
noncomputable def prepareWithCopyFault (C D : Set CodeWord) (loc : CopyCut (I := I) p) :
    Matrix (Output R I p) (Input R I p) ℂ :=
  (((1 : Matrix (Input R I p) (Input R I p) ℂ) ⊗ₖ PairedReplacement.predicateBank p C D) *
    Matrix.basisInclusion (PairedReplacement.allocateBank p)) * copyColumnsWithFault p loc

private def outputBasis : Output R I p ≃ (Probe I p × Bank I p) × Live R I p where
  toFun y := ((y.1.2, y.2), y.1.1)
  invFun y := ((y.2, y.1.1), y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exact coherent probe-only matrix for the faulted compiler.
Its row retains the original probe and every physical predicate lane. -/
noncomputable def copyProbeOp (C D : Set CodeWord) (loc : CopyCut (I := I) p) :
    Matrix (Probe I p × Bank I p) (Probe I p) ℂ :=
  Matrix.of fun y x => ∑ raw : Raw,
    PairedReplacement.predicateBank p C D y.2 (fun k => PrivateRejectionFlags.cleanLane p (raw k)) *
      faultColumns loc.before loc.after loc.replacement (y.1, raw) x

/-- The probe compiler leaves all data and reference registers intact,
even before fixing a record and for coherent joint inputs. -/
theorem prepareWithCopyFault_lift (C D : Set CodeWord) (loc : CopyCut (I := I) p) :
    prepareWithCopyFault (R := R) p C D loc =
      lift (copyProbeOp p C D loc) (Equiv.prodComm _ _) (outputBasis p) := by
  classical
  apply Matrix.ext
  intro y x
  rw [prepareWithCopyFault, Matrix.mul_apply, Fintype.sum_prod_type,
    lift, Matrix.submatrix_apply, Matrix.kronecker_apply]
  rw [Finset.sum_eq_single y.1]
  · change (∑ raw : Raw, _ ) = (∑ raw : Raw, _) *
      (1 : Matrix (Live R I p) (Live R I p) ℂ) y.1.1 x.1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro raw _
    rw [Matrix.mul_basisInclusion_apply, Matrix.kronecker_apply]
    change ((1 : Matrix (Input R I p) (Input R I p) ℂ) y.1 y.1 * _) * _ = _
    rw [Matrix.one_apply_eq, one_mul]
    let B := PairedReplacement.predicateBank p C D y.2
      (fun k => PrivateRejectionFlags.cleanLane p (raw k))
    let A := faultColumns loc.before loc.after loc.replacement (y.1.2, raw) x.2
    let L := (1 : Matrix (Live R I p) (Live R I p) ℂ) y.1.1 x.1
    change B * (L * A) = (B * A) * L
    ring
  · intro z _ hz
    apply Finset.sum_eq_zero
    intro raw _
    rw [Matrix.mul_basisInclusion_apply, Matrix.kronecker_apply]
    change ((1 : Matrix (Input R I p) (Input R I p) ℂ) y.1 z * _) * _ = _
    rw [Matrix.one_apply_ne' hz, zero_mul, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem copyProbeOp_flags_zero (C D : Set CodeWord) (loc : CopyCut (I := I) p)
    (y : Probe I p × Bank I p) (x : Probe I p) (hx : validPair p C D x)
    (hne : copyProbeOp p C D loc y x ≠ 0) :
    PairedReplacement.flags p y.2 = 0 := by
  classical
  change (∑ raw : Raw, _ * faultColumns loc.before loc.after loc.replacement (y.1, raw) x) ≠ 0
    at hne
  obtain ⟨raw, _, hraw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨hb, hc⟩ := mul_ne_zero_iff.mp hraw
  rw [PairedReplacement.predicateBank_entry] at hb
  have he : y.2 = fun k => PairedReplacement.finishedLane p C D (raw k) := by
    by_contra h
    exact hb (ite_eq_right h)
  funext k
  change PairedReplacement.flags p y.2 k = 0
  rw [he]
  change PairedReplacement.reject p C D (raw k) = 0
  apply reject_zero_of_same_outside p C D x (raw k) loc.visit.2.2 hx
  intro t ht
  have ht' : t ≠ loc.visit.2 := fun h => ht (congrArg Prod.snd h)
  exact (copies_agree p loc (y.1, raw) x hc (some k, t) ht').symm

/-- Every nonzero compiled amplitude has the actual all-accept flags
when the incoming probe words are in their respective codes. -/
theorem prepareWithCopyFault_zero_flags (C D : Set CodeWord) (loc : CopyCut (I := I) p)
    (ψ : Input R I p → ℂ) (hψ : ∀ x, ψ x ≠ 0 → validPair p C D x.2)
    (y : Output R I p) (hy : (prepareWithCopyFault p C D loc *ᵥ ψ) y ≠ 0) :
    PairedReplacement.flags p y.2 = 0 := by
  classical
  rw [prepareWithCopyFault_lift, Matrix.mulVec, dotProduct] at hy
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  rw [lift, Matrix.submatrix_apply, Matrix.kronecker_apply] at hx
  obtain ⟨hcx, hψx⟩ := mul_ne_zero_iff.mp hx
  exact copyProbeOp_flags_zero p C D loc (y.1.2, y.2) x.2 (hψ x hψx)
    (mul_ne_zero_iff.mp hcx).1

/-- The native elementary replacement followed by the physical final
flag report, with precisely one faulty final copy SUM. -/
noncomputable def copyBranch (C D : Set CodeWord) (loc : CopyCut (I := I) p) (f : CodeWord) :
    Matrix (WithWork R I p) (Input R I p) ℂ :=
  projectReport p f *
    (ElementaryReplacement.swapColumns p R * prepareWithCopyFault p C D loc)

private theorem appendScratch_mulVec_apply (φ : Output R I p → ℂ)
    (y : Output R I p) (w : CodeWord) :
    (Matrix.basisInclusion (appendScratch p) *ᵥ φ) (y, w) =
      if w = 0 then φ y else 0 := by
  classical
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single y]
  · change (if (y, w) = (y, 0) then (1 : ℂ) else 0) * φ y = _
    by_cases hw : w = 0 <;> simp [hw]
  · intro x _ hx
    change (if (y, w) = (x, 0) then (1 : ℂ) else 0) * φ x = 0
    rw [ite_eq_right (fun h => hx (congrArg Prod.fst h).symm), zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- Exact unnormalized output for arbitrary coherent joint input on valid
probe pairs. The all-accept report attaches clean scratch to the real
faulted compiler output, and all other flag reports have zero amplitude. -/
theorem copyBranch_mulVec (C D : Set CodeWord) (loc : CopyCut (I := I) p) (f : CodeWord)
    (ψ : Input R I p → ℂ) (hψ : ∀ x, ψ x ≠ 0 → validPair p C D x.2) :
    copyBranch p C D loc f *ᵥ ψ =
      if f = 0 then Matrix.basisInclusion (appendScratch p) *ᵥ
        (prepareWithCopyFault p C D loc *ᵥ ψ) else 0 := by
  classical
  let φ := prepareWithCopyFault p C D loc *ᵥ ψ
  have hf : ∀ x : Output R I p, φ x ≠ 0 → PairedReplacement.flags p x.2 = 0 :=
    fun x hx => prepareWithCopyFault_zero_flags p C D loc ψ hψ x hx
  rw [copyBranch, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change projectReport p f *ᵥ (ElementaryReplacement.swapColumns p R *ᵥ φ) = _
  rw [ElementaryReplacement.swapColumns_mulVec_zero_flags p φ hf]
  funext ⟨y, w⟩
  rw [projectReport, Matrix.mulVec_diagonal]
  change _ = (if f = 0 then Matrix.basisInclusion (appendScratch p) *ᵥ φ else 0) (y, w)
  simp only [ite_apply, Pi.zero_apply, appendScratch_mulVec_apply]
  by_cases hy : φ y = 0
  · simp [hy]
  · rw [hf y hy]
    by_cases he : f = 0
    · subst f
      simp
    · have he' : (0 : CodeWord) ≠ f := Ne.symm he
      simp [he, he']

/-- For an admissible raw pair, the faulted copy and compiler program
acts on the probe and bank factors alone. The actual physical
projection and swap leave the other factors intact. -/
theorem copyBranch_separated (C D : Set CodeWord) (loc : CopyCut (I := I) p)
    (u : Probe I p → ℂ) (v : Live R I p → ℂ)
    (hu : ∀ raw, u raw ≠ 0 → validPair p C D raw) (f : CodeWord) (y : Output R I p)
    (w : CodeWord) :
    (copyBranch p C D loc f *ᵥ fun x => u x.2 * v x.1) (y, w) =
      if f = 0 ∧ w = 0 then
        (copyProbeOp p C D loc *ᵥ u) (y.1.2, y.2) * v y.1.1
      else 0 := by
  rw [copyBranch_mulVec p C D loc _ _ (fun x hx => hu x.2 (fun hz => hx (by simp [hz])))]
  by_cases hf : f = 0
  · rw [ite_eq_left hf, appendScratch_mulVec_apply, prepareWithCopyFault_lift]
    simp only [hf, true_and]
    have he := congrFun (lift_mulVec (copyProbeOp p C D loc)
      (Equiv.prodComm _ _) (outputBasis p) u v) y
    change (lift (copyProbeOp p C D loc) (Equiv.prodComm _ _) (outputBasis p) *ᵥ
      fun x => u x.2 * v x.1) y = _ at he
    rw [he]
    rfl
  · simp [hf]

local instance : Fintype (TailReference R I p) := inferInstance
local instance : Fintype (Live (TailReference R I p) I p) := inferInstance
local instance : Fintype (Output (TailReference R I p) I p) := inferInstance

/-- The five-block factory with a replacement in the final copy network.
The actual final flags and the elementary replacement are retained. -/
noncomputable def nativeCopyBranch (α : CodeWord) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (loc : CopyCut (I := I) p)
    (f : CodeWord) : Matrix (TailOutput R I p) R ℂ :=
  copyBranch p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) loc f *
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

/-- The clean five-block head satisfies the exact code support needed
for the faulty copy contract. All amplitudes retain the live reference. -/
theorem nativeCopyBranch_mulVec (α : CodeWord) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (loc : CopyCut (I := I) p) (f : CodeWord) (ψ : R → ℂ) :
    nativeCopyBranch p α ha h₀ e loc f *ᵥ ψ =
      if f = 0 then Matrix.basisInclusion (appendScratch p) *ᵥ
        (prepareWithCopyFault p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) loc *ᵥ
          tailKet p α h₀ d 0 ψ) else 0 := by
  rw [nativeCopyBranch, ← Matrix.mulVec_mulVec, nativeTailInput_mulVec p α ha h₀ e hm]
  exact copyBranch_mulVec p _ _ loc f _ fun x hx => tailKet_probeCodes p α h₀ 0 ψ x hx

/-- Both data blocks keep the clean zero-label state on the accepting
branch. The reference and the preliminary profile factor unchanged.
Only the final probe and bank coefficient is evaluated with the fault. -/
theorem nativeCopyBranch_clean_blocks (α : CodeWord) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (loc : CopyCut (I := I) p) (ψ : R → ℂ)
    (y : Output (TailReference R I p) I p) (w : CodeWord) :
    let C := (zeroLabelCode α h₀ d).toAddSubgroup
    let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
    let r := y.1.1.1.1
    (nativeCopyBranch p α ha h₀ e loc 0 *ᵥ ψ) (y, w) =
      if w = 0 then
        (copyProbeOp p (C : Set CodeWord) (D : Set CodeWord) loc *ᵥ
          fun raw => syndromeTarget C (fun i => raw (false, i)) *
            syndromeTarget D (fun i => raw (true, i))) (y.1.2, y.2) *
        (ψ r.1.1 * syndromeTarget C y.1.1.1.2 * FactoryProbes.probeProfile p C 0 r.1.2 r.2 *
          syndromeTarget C y.1.1.2)
      else 0 := by
  classical
  dsimp only
  rw [nativeCopyBranch_mulVec p α ha h₀ e hm, ite_eq_left rfl, appendScratch_mulVec_apply]
  congr 1
  rw [prepareWithCopyFault_lift]
  let C := (zeroLabelCode α h₀ d).toAddSubgroup
  let D := (reedSolomon α (2 * d + 1)).toAddSubgroup
  let u : Probe I p → ℂ := fun raw => syndromeTarget C (fun i => raw (false, i)) *
    syndromeTarget D (fun i => raw (true, i))
  let v : Live (TailReference R I p) I p → ℂ := fun t =>
    ψ t.1.1.1.1 * syndromeTarget C t.1.2 *
      FactoryProbes.probeProfile p C 0 t.1.1.1.2 t.1.1.2 * syndromeTarget C t.2
  have h : tailKet p α h₀ d 0 ψ =
      fun x => u x.2 * v x.1 := by
    funext x
    change ψ x.1.1.1.1.1 * syndromeTarget C x.1.1.2 *
      syndromeTarget C (fun i => x.2 (false, i)) * syndromeTarget D (fun i => x.2 (true, i)) *
      FactoryProbes.probeProfile p C 0 x.1.1.1.1.2 x.1.1.1.2 * syndromeTarget C x.1.2 = _
    dsimp only [u, v]
    ring
  rw [h]
  exact congrFun (lift_mulVec (copyProbeOp p (C : Set CodeWord) (D : Set CodeWord) loc)
    (Equiv.prodComm _ _) (outputBasis p) u v) y

end

end FTQCLean.AharonovBenOr.FinalFactoryFault
