/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.WaitCompleteness

/-!
# Normalization at the early waits and at active gates

Trace preservation for one fault in the resource preparation or the forward layer, and then for
every active gate and every live wait.
-/

section

open Matrix Finset

namespace FTQCLean.AharonovBenOr.FactoryMass

open PreparedFactory RecoveryFaultSets FactoryInstrumentBoundary FactoryDecodedInstrument
open FactoryInitialization (Initializer)
open FactorySelectionCoverage (SelectionTick gates)
open RecoveryComplementaryActiveCoverage (Cut)
open FactoryOutputRecovery (branchSlice)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] {k : ℕ}

local notation "W" => (I → ZMod p)
local notation "D" => ZMod p
local notation "Work" => TailOutput Unit I p
local notation "TRef" => TailReference Unit I p
local notation "JunkI" => Junk I p
local notation "Branches" => W → Matrix Work Unit ℂ

/-!
## Local completeness of the five native polynomial resources

A physical seed Fourier or fill gate is replaced before the five
words are assembled. Its full matrix acts on the original ports.
The proof computes the joint norm before any acceptance decision.
-/

section

local instance seedMassInst1 : Fintype TRef := inferInstance
local instance seedMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance seedMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance seedMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance seedMassInst5 : Fintype Work := inferInstance
local instance seedMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance seedMassInst7 : Fintype JunkI := inferInstance

variable {J : Type} [Fintype J]

open FTQCLean.CircuitGram FTQCLean.RecordedKraus
open FactoryPreliminaryInstrument
open AddressedFaultSupport (eval eval_unitary)

local notation "Spect" => Spectators Unit I p
local notation "Live" => PrivateRejectionFlags.LiveData Spect I p
local notation "H" => Head Unit I p
local notation "Bank" => PrivateRejectionFlags.Bank I p
local notation "Raw" => PrivateRejectionFlags.Raw I p
local notation "Pre" => WithPreBank Unit I p
local notation "In" => TailInput Unit I p
local notation "Grid" => RepeatedExtraction.Basis I I p
local notation "Lane" => PrivateRejectionFlags.Lane I p

local instance seedMassInst8 : Fintype H := inferInstance
local instance seedMassInst9 : Fintype Live := inferInstance
local instance seedMassInst10 : Fintype Pre := inferInstance
local instance seedMassInst11 : Fintype In := inferInstance
local instance seedMassInst12 : DecidableEq W := inferInstance
local instance seedMassInst13 : DecidableEq Spect := inferInstance
local instance seedMassInst14 : DecidableEq Live := inferInstance
local instance seedMassInst15 : DecidableEq H := inferInstance
local instance seedMassInst16 : DecidableEq Pre := inferInstance
local instance seedMassInst17 : DecidableEq TRef := inferInstance
local instance seedMassInst18 : DecidableEq In := inferInstance

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

open FactoryResourceInstrument (ketWeight attachResource attachResource_gram
  resourceInput_eq beforeControl beforeControl_isometry control_beforeControl)
open RecoveryComplementaryEarly (resourceInput)

theorem weight_from_matrix (M : J → Matrix W W ℂ) (h : MatrixTP M)
    (a : J → W → ℂ) (he : ∀ j x, M j x 0 = a j x) :
    ∑ j, ketWeight p (a j) = 1 := by
  have hc := congrArg (fun N : Matrix W W ℂ => N 0 0)
    (show ∑ j, (M j)ᴴ * M j = 1 from h)
  simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, he, ketWeight] using hc

open scoped _root_.Classical in
theorem seed_weight (i : Fin k) (M : J → Matrix D D ℂ) (h : MatrixTP M) :
    ∑ j, ketWeight p (seedReplacementLinear p α ha h₀ e i (M j)) = 1 := by
  let U := fun l => if l ∈ Set.range e then weightedFourier p 1 else (1 : Matrix D D ℂ)
  have hu : ∀ l, U l ∈ Matrix.unitaryGroup D ℂ := by
    intro l
    dsimp only [U]
    split
    · exact weightedFourier_unitary p 1
    exact one_mem _
  let gs := (ZeroLabelEncoder.schedule e
    (ZeroLabelEncoder.encode α ha h₀ e)).map FeedbackGate.addressed
  have hc := (h.lane (e i) U hu).follow (Matrix.mem_unitaryGroup_iff'.mp (eval_unitary gs))
  refine weight_from_matrix p _ hc _ ?_
  intro j x
  change _ = (eval gs *ᵥ seedReplacementColumn p e i (M j)) x
  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  exact sum_congr rfl fun y _ =>
    congrArg (eval gs x y * ·) (seedReplacementColumn_eq p e i (M j) y).symm

theorem fill_weight (before after : List (FeedbackGate I p)) (g : FeedbackGate I p)
    (M : J → Matrix (Ports p g.ports) (Ports p g.ports) ℂ) (h : MatrixTP M) :
    ∑ j, ketWeight p (fillReplacementLinear p e before after g (M j)) = 1 := by
  let U := (FifthPreparation.seedFourier p e).op
  let V := eval (before.map FeedbackGate.addressed)
  let T := eval (after.map FeedbackGate.addressed)
  have hu : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (FifthPreparation.seedFourier p e).op_mem_unitaryGroup
  have hv : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp (eval_unitary _)
  have ht : Tᴴ * T = 1 := Matrix.mem_unitaryGroup_iff'.mp (eval_unitary _)
  have hc := ((h.ports g.ports).start (isometry_mul hv hu)).follow ht
  refine weight_from_matrix p _ hc _ ?_
  intro j x
  let B : Matrix W W ℂ := ManyBody.place (X := fun _ : I => D) g.ports (M j)
  change (T * (B * (V * U)) : Matrix W W ℂ) x 0 =
    (T *ᵥ (B *ᵥ (V *ᵥ (fun y => U y 0)))) x
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [← Matrix.mul_assoc]
  rfl

theorem resource_tp (b : SourceResource ⊕ ProbeResource) (a : J → W → ℂ)
    (h : ∑ j, ketWeight p (a j) = 1) :
    MatrixTP (fun j => resourceInput (R := Unit) p α ha h₀ e b (a j)) := by
  have hc : MatrixTP (fun j => attachResource (R := Unit) p α ha h₀ e b (a j)) := by
    change ∑ j, (attachResource (R := Unit) p α ha h₀ e b (a j))ᴴ *
      attachResource p α ha h₀ e b (a j) = 1
    simp only [attachResource_gram, ← Finset.sum_smul, h, one_smul]
  have hp := hc.follow (beforeControl_isometry p α ha h₀ k)
  refine (hp.follow (control_isometry p α ha h₀)).congr ?_
  intro j
  exact (control_beforeControl p α ha h₀ k _).trans (resourceInput_eq p α ha h₀ e b _).symm

theorem preparation_tp (b : SourceResource ⊕ ProbeResource)
    (l : NativePreparationLocation p α ha h₀ e)
    (M : J → Matrix (l.Local p) (l.Local p) ℂ) (h : MatrixTP M) :
    MatrixTP (fun j => resourceInput (R := Unit) p α ha h₀ e b
      (locatedPreparation p α ha h₀ e l (M j))) := by
  apply resource_tp p α ha h₀ e b
  cases l with
  | seed i => exact seed_weight p α ha h₀ e i M h
  | fill u v g _ => exact fill_weight p e u v g M h

end

/-!
## Completeness for the early part of the complementary schedule

The operation label determines which exact family of local matrices
must be complete. Recompilation changes the dual code in the later
bank and retains the earlier gate at its physical list position.
-/

section

local instance earlyGatesInst1 : Fintype TRef := inferInstance
local instance earlyGatesInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance earlyGatesInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance earlyGatesInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance earlyGatesInst5 : Fintype Work := inferInstance
local instance earlyGatesInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance earlyGatesInst7 : Fintype JunkI := inferInstance

variable {J : Type} [Fintype J]

open RecoveryComplementaryClock (earlyLabel corrected)
open RecoveryComplementaryEarly (Fault ofOriginal ofOriginal_recompile)
open FactoryWireClock (phase)
open FactoryInitializerInstrument (nativeBranch)

variable [Nonempty I] (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
  (e : Fin k ↪ I)

open FactoryGateIndex (Tick GateReplacement index_split)
open FactoryResourceCoverage (BlockTick Fill)
open ElementaryReplacement (coordinates)
open AddressedFaultSupport (eval_unitary)

omit [Nonempty I] in
def GateTP (g : Tick p α ha h₀ e) (M : J → GateReplacement p g) : Prop := by
  cases g with
  | seed _ _ | inverse _ => exact MatrixTP (X := D) (Y := D) M
  | fill _ i =>
    let gs := Fill p α ha h₀ e
    let l : NativePreparationLocation p α ha h₀ e :=
      .fill (gs.take i.val) (gs.drop (i.val + 1)) gs[i.val] (index_split gs i)
    exact MatrixTP (X := l.Local p) (Y := l.Local p) M
  | forward i =>
    exact ForwardTP p (FactoryForwardClock.schedule I)[i.val].2 M
  | privateProgram i =>
    rcases i with (i | i) | (i | i) <;> exact MatrixTP (fun j => (M j).val)
  | coupling _ | selection _ => exact MatrixTP (fun j => (M j).val)

theorem one_block_normal (b : BlockTick) (l : NativePreparationLocation p α ha h₀ e)
    (M : J → Matrix (l.Local p) (l.Local p) ℂ) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      ((FactoryGateIndex.inResource p b l (M j)).branch p)) := by
  let r := FactoryInitialization.blockResource (coordinates (Fin 5))[b.val]
  refine recompile_normal p α ha h₀ e (fun j => FactoryGateIndex.inResource p b l (M j))
    (fun j => .preparation r l (M j)) ?_ (preparation_tp p α ha h₀ e r l M h)
  intro j
  dsimp only [r, FactoryGateIndex.inResource]
  cases FactoryInitialization.blockResource (coordinates (Fin 5))[b.val] <;> rfl

set_option maxHeartbeats 1000000 in
-- Each branch instantiates a dependent matrix family on a different physical port type.
theorem gate_normal (g : Tick p α ha h₀ e) (hl : earlyLabel p (g.step p) = true)
    (M : J → GateReplacement p g) (h : GateTP p α ha h₀ e g M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      ((g.fault p (M j)).branch p)) := by
  cases g with
  | seed b i =>
    exact one_block_normal p α ha h₀ e b (.seed (FactoryGateIndex.seedIndex i)) M h
  | fill b i =>
    let gs := Fill p α ha h₀ e
    exact one_block_normal p α ha h₀ e b (.fill (gs.take i.val)
      (gs.drop (i.val + 1)) gs[i.val] (index_split gs i)) M h
  | forward i =>
    let q := (FactoryForwardClock.schedule I)[i.val]
    exact recompile_normal p α ha h₀ e (fun j => (Tick.forward i : Tick p α ha h₀ e).fault p (M j))
      (fun j => .forward q.1 (FactoryGateIndex.headFault p q.2 (M j))) (fun _ => rfl)
      (forward_tp p α ha h₀ e q.1 q.2 M h)
  | inverse i =>
    exact recompile_normal p α ha h₀ e (fun j => (Tick.inverse i : Tick p α ha h₀ e).fault p (M j))
      (fun j => .late (.inverseRotation (coordinates I)[i.val] (M j))) (fun _ => rfl)
      (inverse_tp p α ha h₀ e (coordinates I)[i.val] M h)
  | coupling i =>
    let gs := ElementaryCoupling.cellSteps p
    let d := fun j => (⟨gs.take i.gate.val, i.activeGate _, gs.drop (i.gate.val + 1),
      index_split gs i.gate, (M j).val, (M j).property⟩ : ElementaryCoupling.CellFault p)
    exact recompile_normal p α ha h₀ e (fun j => (Tick.coupling i : Tick p α ha h₀ e).fault p (M j))
      (fun j => .late (.couplingGate (i.activeLane _) (d j))) (fun _ => rfl)
      (elementary_tp p α ha h₀ e (i.activeLane _) d (gs.take i.gate.val) (gs.drop (i.gate.val + 1))
        (fun _ => rfl) (fun _ => rfl) h)
  | selection i => simp [earlyLabel, Tick.step, phase] at hl
  | privateProgram i =>
    rcases i with (i | i) | (i | i)
    · let vs := PrivateRejectionFlags.visits I
      let g : Tick p α ha h₀ e := .privateProgram (.inl (.copy i))
      exact recompile_normal p α ha h₀ e (fun j => g.fault p (M j))
        (fun j => .preliminaryCopy ⟨vs.take i.val, vs[i.val], vs.drop (i.val + 1),
          index_split vs i, (M j).val, (M j).property⟩) (fun _ => rfl)
        (preliminaryCopy_tp p α ha h₀ e (vs.take i.val) (vs.drop (i.val + 1))
          (fun j => (M j).val) h)
    · let C : Set W := zeroLabelCode α h₀ k
      let gs := PrivateRejectionFlags.laneSchedule p C
      let g : Tick p α ha h₀ e := .privateProgram (.inl (.compiler i))
      let d := fun j => (⟨gs.take i.gate.val, i.activeGate p gs, gs.drop (i.gate.val + 1),
        index_split gs i.gate, (M j).val, (M j).property⟩ : PredicateLocation p C)
      have hm : MatrixTP (fun j => (M j).val) := h
      have hh := hm.follow (Matrix.mem_unitaryGroup_iff'.mp (eval_unitary
        ((gs.drop (i.gate.val + 1)).map FeedbackGate.addressed)))
      have ht := hh.start (Matrix.mem_unitaryGroup_iff'.mp (eval_unitary
        ((gs.take i.gate.val).map FeedbackGate.addressed)))
      exact recompile_normal p α ha h₀ e (fun j => g.fault p (M j))
        (fun j => .preliminaryPredicate (i.activeLane p gs) (d j)) (fun _ => rfl)
        (preliminaryBank_tp p α ha h₀ e (i.activeLane p gs) d ht)
    · simp [earlyLabel, Tick.step, FactoryPrivateGateCoverage.Tick.label, phase] at hl
    · simp [earlyLabel, Tick.step, FactoryPrivateGateCoverage.Tick.label, phase] at hl

end

end

end FTQCLean.AharonovBenOr.FactoryMass

/-!
## Every active cut of the physical factory preserves total mass

The admissibility condition at a gate is the Gram identity on its
own ports. At an initializer it is the one-dit preparation norm.
The true flag, retained work and local environment all contribute to
the normalization derived here.
-/

namespace FTQCLean.AharonovBenOr.FactoryMass

open PreparedFactory RecoveryFaultSets FactoryInstrumentBoundary FactoryDecodedInstrument
open FactoryInitialization (Initializer)
open FactorySelectionCoverage (SelectionTick gates)
open RecoveryComplementaryActiveCoverage (Cut)
open FactoryOutputRecovery (branchSlice)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] {k : ℕ}

local notation "W" => (I → ZMod p)
local notation "D" => ZMod p
local notation "Work" => TailOutput Unit I p
local notation "TRef" => TailReference Unit I p
local notation "JunkI" => Junk I p
local notation "Branches" => W → Matrix Work Unit ℂ

local instance activeMassInst1 : Fintype TRef := inferInstance
local instance activeMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance activeMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance activeMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance activeMassInst5 : Fintype Work := inferInstance
local instance activeMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance activeMassInst7 : Fintype JunkI := inferInstance

variable {J : Type} [Fintype J]

open RecoveryComplementaryClock (earlyLabel corrected)
open RecoveryComplementaryEarly (Fault ofOriginal ofOriginal_recompile)
open FactoryWireClock (phase)
open FactoryInitializerInstrument (nativeBranch)

variable [Nonempty I] (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
  (e : Fin k ↪ I)

open FactoryNativeRecovery (ActiveLocation ActiveReplacement)
open RecoveryComplementaryClock (EarlyOccurrence originalSlice early_operation_label)

def ActiveTP (s : ActiveLocation p α ha h₀ e)
    (M : J → ActiveReplacement p s) : Prop :=
  match s, M with
  | .inl g, M => GateTP p α ha h₀ e g M
  | .inr (.inl _), M => KetTP p M
  | .inr (.inr _), M => MatrixTP M

theorem early_normal (hp : 1 ≤ k)
    (q : EarlyOccurrence p α ha h₀ e) (s : ActiveLocation p α ha h₀ e)
    (hs : s.occurrence p = (originalSlice p α ha h₀ e).at p q)
    (M : J → ActiveReplacement p s) (h : ActiveTP p α ha h₀ e s M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (FactoryNativeRecovery.Location.branch p hp (.inl s) (M j))) := by
  have hl := early_operation_label p α ha h₀ e q
  rw [← hs] at hl
  rcases s with g | init | t
  · rw [ActiveLocation.occurrence, g.operation_occurrence] at hl
    exact gate_normal p α ha h₀ e g hl M h
  · rw [ActiveLocation.occurrence, init.property] at hl
    exact early_birth p α ha h₀ e hp init.val.2 hl M h
  · rw [ActiveLocation.occurrence, FactoryWireCoverage.terminalOccurrence_operation] at hl
    cases t <;> simp [earlyLabel, FactoryTerminalClock.Tick.step, phase] at hl

def CutTP (c : Cut p α ha h₀ e) (M : J → c.Replacement p) : Prop :=
  match c, M with
  | .early s, M => ActiveTP p α ha h₀ e s.active M
  | .birth _, M => KetTP p M
  | .program t, M => ProgramTP p α h₀ t M
  | .selection _, M => MatrixTP (fun j => (M j).val)
  | .terminal _, M => MatrixTP M

theorem cut_normal (hp : 1 ≤ k) (c : Cut p α ha h₀ e) (M : J → c.Replacement p)
    (h : CutTP p α ha h₀ e c M) :
    Normal p (fun j => Cut.branch (R := Unit) p α ha h₀ e hp c (M j)) := by
  cases c with
  | early q => exact early_normal p α ha h₀ e hp q.tick q.active q.original M h
  | birth q => exact late_birth p α ha h₀ e q.location M h
  | program t => exact program_normal p α ha h₀ e t M h
  | selection t => exact swap_normal p α ha h₀ e t M h
  | terminal t => exact terminal_normal p α ha h₀ e t M h

end

end FTQCLean.AharonovBenOr.FactoryMass

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open FactoryMass

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  (b : Bool)

/-- A family whose only obligation is the completeness equation
at the marked local operation, before any work is discarded. -/
structure LocalProgram (L : Type) (condition : ∀ {J : Type} [Fintype J], (J → L) → Prop) where
  Label : Type
  [finite : Fintype Label]
  ops : Label → L
  complete : condition ops

attribute [instance] LocalProgram.finite

abbrev ActiveDevice (i : f.Active b) :=
  LocalProgram ((f.asCut b i).Replacement p)
    (fun {_} _ => CutTP p f.points f.inj f.nz (f.seeds b) (f.asCut b i))

open PreparedFactory FactoryInstrumentBoundary

local instance activeRecordPre : Fintype (PreBank I p) := inferInstance
local instance activeRecordProbe : Fintype (PairedReplacement.Probe I p) := inferInstance
local instance activeRecordBank : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance activeRecordJunk : Fintype (Junk I p) := inferInstance
local instance activeRecordFinite : Fintype (Records I p) := inferInstance

variable [Nonempty I] (hp : 0 < f.degree)

set_option maxHeartbeats 850000 in
-- The recorded work product is written in two equivalent dependent layouts.
def channelOfNormal (i : f.Internal b) {J : Type} [Fintype J] (M : J → f.Payload b i)
    (h : Normal p (fun j => f.markedRun b hp i (M j))) : f.CutChannel b hp i where
  Label := J
  ops := M
  mass := by
    dsimp only [slice]
    exact Normal.mass (J := J) (A := fun j => f.markedRun b hp i (M j)) p h

def activeChannel (i : f.Active b) (d : f.ActiveDevice b i) :
    f.CutChannel b hp (.inl i) :=
  f.channelOfNormal b hp (.inl i) (J := d.Label) d.ops
    (cut_normal p f.points f.inj f.nz (f.seeds b)
      (f.sourceDegree_pos hp b) (f.asCut b i) d.ops d.complete)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

/-!
## An inhabited family at every active address

An omitted gate has a single identity Kraus operator on its declared
ports. A defective initializer may emit a fixed symbol instead.
These replacements exist even at cuts with dependent local dimensions.
-/

namespace FTQCLean.AharonovBenOr.FactoryMass

open PreparedFactory
open FactoryGateIndex (Tick GateReplacement HeadInput)
open FactoryNativeRecovery (ActiveLocation ActiveReplacement)
open RecoveryComplementaryActiveCoverage (Cut)
open PreparedFactory.Schedule (HeadGate)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] {k : ℕ}

theorem MatrixTP.singleton {X : Type} [Fintype X] [DecidableEq X] :
    MatrixTP (fun _ : Unit => (1 : Matrix X X ℂ)) := by
  change ∑ _ : Unit, (1 : Matrix X X ℂ)ᴴ * 1 = 1
  simp

theorem ket_singleton (a : ZMod p) : KetTP p (fun _ : Unit => Pi.single a 1) := by
  let V := Matrix.of fun x (_ : PUnit) => (Pi.single a (1 : ℂ)) x
  change ∑ _ : Unit, Vᴴ * V = 1
  rw [Fintype.sum_unique]
  ext i j
  simp [V, Matrix.mul_apply, Pi.single_apply, Subsingleton.elim i j]

theorem head_omit (g : HeadGate) :
    ∃ M : Unit → Matrix (HeadInput p g) (HeadInput p g) ℂ, ForwardTP p g M := by
  cases g with
  | sum12 | sum34 =>
    exact ⟨fun _ => (1 : Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ),
      MatrixTP.singleton (X := ZMod p × ZMod p)⟩
  | firstFourier | thirdFourier =>
    exact ⟨fun _ => (1 : Matrix (ZMod p) (ZMod p) ℂ), MatrixTP.singleton (X := ZMod p)⟩

theorem port_omit (v : Finset I) :
    ∃ M : Unit → {K : Matrix (I → ZMod p) (I → ZMod p) ℂ //
      K ∈ ManyBody.supportedOperators (fun _ : I => ZMod p) v},
      MatrixTP (fun j => (M j).val) :=
  ⟨fun _ => ⟨1, one_mem _⟩, MatrixTP.singleton⟩

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

set_option maxHeartbeats 650000 in
-- Each constructor specializes a different support subtype of the port matrix.
theorem gate_omit (g : Tick p α ha h₀ e) :
    ∃ M : Unit → GateReplacement p g, GateTP p α ha h₀ e g M := by
  cases g with
  | seed _ _ | inverse _ =>
    exact ⟨fun _ => (1 : Matrix (ZMod p) (ZMod p) ℂ), MatrixTP.singleton (X := ZMod p)⟩
  | fill b i =>
    let g := (FactoryResourceCoverage.Fill p α ha h₀ e)[i.val]
    exact ⟨fun _ => (1 : Matrix (Ports p g.ports) (Ports p g.ports) ℂ),
      MatrixTP.singleton (X := Ports p g.ports)⟩
  | forward i => exact head_omit p (FactoryForwardClock.schedule I)[i.val].2
  | privateProgram i =>
    rcases i with (i | i) | (i | i)
    · exact port_omit p (FactoryInitialization.copyGate p
        (PrivateRejectionFlags.visits I)[i.val]).ports
    · exact port_omit p (i.activeGate p _).addressed.ports
    · exact port_omit p (FactoryInitialization.copyGate p
        (PairedReplacement.visits I)[i.val]).ports
    · exact port_omit p (i.activeGate p _ _).addressed.ports
  | coupling i => exact port_omit p ((i.activeGate _).addressed p).ports
  | selection i => exact port_omit p (FactorySelectionCoverage.gates (I := I) p)[i.val].ports

theorem active_omit (s : ActiveLocation p α ha h₀ e) (a : ZMod p) :
    ∃ M : Unit → ActiveReplacement p s, ActiveTP p α ha h₀ e s M := by
  rcases s with g | l | t
  · exact gate_omit p α ha h₀ e g
  · exact ⟨_, ket_singleton p a⟩
  · exact ⟨fun _ => (1 : Matrix (ZMod p) (ZMod p) ℂ), MatrixTP.singleton (X := ZMod p)⟩

theorem cut_omit (c : Cut p α ha h₀ e) (a : ZMod p) :
    ∃ M : Unit → c.Replacement p, CutTP p α ha h₀ e c M := by
  cases c with
  | early q => exact active_omit p α ha h₀ e q.active a
  | birth q => exact ⟨_, ket_singleton p a⟩
  | terminal q =>
    exact ⟨fun _ => (1 : Matrix (ZMod p) (ZMod p) ℂ), MatrixTP.singleton (X := ZMod p)⟩
  | program t => cases t <;> exact ⟨fun _ => ⟨1, one_mem _⟩, MatrixTP.singleton⟩
  | selection t => exact ⟨fun _ => ⟨1, one_mem _⟩, MatrixTP.singleton⟩

end

end FTQCLean.AharonovBenOr.FactoryMass

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  (f : PolynomialFrame I p) (b : Bool)

def omitActive (i : f.Active b) (a : ZMod p) : f.ActiveDevice b i :=
  let h := FactoryMass.cut_omit p f.points f.inj f.nz (f.seeds b) (f.asCut b i) a
  ⟨Unit, h.choose, h.choose_spec⟩

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

end

section

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FactoryMass

open PreparedFactory RecoveryFaultSets FactoryInstrumentBoundary FactoryDecodedInstrument
open FactoryInitialization (Initializer)
open FactorySelectionCoverage (SelectionTick gates)
open FactoryOutputRecovery (branchSlice)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] {k : ℕ}

local notation "W" => (I → ZMod p)
local notation "D" => ZMod p
local notation "Work" => TailOutput Unit I p
local notation "TRef" => TailReference Unit I p
local notation "JunkI" => Junk I p
local notation "Branches" => W → Matrix Work Unit ℂ

/-!
## Resource preparation with an arbitrary live-wire idle channel

Install the channel on the live prefix at its actual cut. Passing
through blank extension does not move the fault to another word.
The selected block and the cut are common to all environment labels.
-/

section

local instance resourceWaitMassInst1 : Fintype TRef := inferInstance
local instance resourceWaitMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance resourceWaitMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance resourceWaitMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance resourceWaitMassInst5 : Fintype Work := inferInstance
local instance resourceWaitMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance resourceWaitMassInst7 : Fintype JunkI := inferInstance

variable {J : Type} [Fintype J]

open FTQCLean.CircuitGram FTQCLean.RecordedKraus
open FactoryPreliminaryInstrument
open AddressedFaultSupport (eval eval_unitary)

local notation "Spect" => Spectators Unit I p
local notation "Live" => PrivateRejectionFlags.LiveData Spect I p
local notation "H" => Head Unit I p
local notation "Bank" => PrivateRejectionFlags.Bank I p
local notation "Raw" => PrivateRejectionFlags.Raw I p
local notation "Pre" => WithPreBank Unit I p
local notation "In" => TailInput Unit I p
local notation "Grid" => RepeatedExtraction.Basis I I p
local notation "Lane" => PrivateRejectionFlags.Lane I p

local instance resourceWaitMassInst8 : Fintype H := inferInstance
local instance resourceWaitMassInst9 : Fintype Live := inferInstance
local instance resourceWaitMassInst10 : Fintype Pre := inferInstance
local instance resourceWaitMassInst11 : Fintype In := inferInstance
local instance resourceWaitMassInst12 : DecidableEq W := inferInstance
local instance resourceWaitMassInst13 : DecidableEq Spect := inferInstance
local instance resourceWaitMassInst14 : DecidableEq Live := inferInstance
local instance resourceWaitMassInst15 : DecidableEq H := inferInstance
local instance resourceWaitMassInst16 : DecidableEq Pre := inferInstance
local instance resourceWaitMassInst17 : DecidableEq TRef := inferInstance
local instance resourceWaitMassInst18 : DecidableEq In := inferInstance

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

local notation "DitOp" => Matrix D D ℂ
local notation "Src" => (zeroLabelCode α h₀ k : Set W)
local notation "Dual" => (reedSolomon α (Fintype.card I - k) : Set W)

open RecoveryComplementaryClock (corrected)
open RecoveryComplementaryEarly (recompile_elementaryTail)
open FactoryResourceClock (Cut seedSites singleHead)
open FactoryResourceInstrument (ketWeight attachResource resourceInput_eq)
open ZeroLabelEncoder (schedule encode)
open AddressedOnsiteClock (run)

theorem seed_run_unitary (sites : List I) :
    run (fun _ : I => weightedFourier p 1) sites ∈ Matrix.unitaryGroup W ℂ := by
  induction sites with
  | nil => exact one_mem _
  | cons i sites ih =>
    rw [run, ManyBody.placeAt_eq_piKronecker]
    apply mul_mem ih
    apply Matrix.piKronecker_mem_unitaryGroup
    intro l
    by_cases h : l = i
    · subst l
      rw [Function.update_self]
      exact weightedFourier_unitary p 1
    rw [Function.update_of_ne h]
    exact one_mem _

theorem wait_weight_aux (U V : Matrix W W ℂ)
    (hu : U ∈ Matrix.unitaryGroup W ℂ) (hv : V ∈ Matrix.unitaryGroup W ℂ)
    (i : I) (M : J → DitOp) (h : MatrixTP M) :
    ∑ j, ketWeight p (fun y =>
      (U * ManyBody.placeAt (X := fun _ : I => D) i (M j) *
        Matrix.of (fun x (_ : Unit) => V x 0)) y ()) = 1 := by
  have ht := ((h.put i).follow (Matrix.mem_unitaryGroup_iff'.mp hu)).start
    (Matrix.mem_unitaryGroup_iff'.mp hv)
  refine weight_from_matrix p _ ht _ ?_
  intro j x
  rfl

theorem seed_cut_weight {gs : List (FeedbackGate I p)} (n : Fin ((seedSites e).length + 1))
    (i : I) (M : J → DitOp) (h : MatrixTP M) :
    ∑ j, ketWeight p (fun y =>
      (Cut.seed (p := p) (e := e) (gs := gs) n).waitColumn p i trivial (M j) y ()) = 1 :=
  wait_weight_aux p _ _ (mul_mem (eval_unitary (gs.map FeedbackGate.addressed))
    (seed_run_unitary p ((seedSites e).drop n.val)))
    (seed_run_unitary p ((seedSites e).take n.val)) i M h

theorem wait_weight {gs : List (FeedbackGate I p)} (c : Cut p e gs) (i : I) (hi : c.Live p i)
    (M : J → DitOp) (h : MatrixTP M) :
    ∑ j, ketWeight p (fun y => c.waitColumn p i hi (M j) y ()) = 1 := by
  cases c with
  | allocate n =>
    refine Eq.trans ?_ (seed_cut_weight p e (gs := gs) 0 i M h)
    refine sum_congr rfl fun j _ => ?_
    rw [Cut.allocate_wait_eq p n i hi (M j)]
  | seed n => exact seed_cut_weight p e (gs := gs) n i M h
  | fill n =>
    exact wait_weight_aux p _ _ (eval_unitary ((gs.drop n.val).map FeedbackGate.addressed))
      (mul_mem (eval_unitary ((gs.take n.val).map FeedbackGate.addressed))
        (FifthPreparation.seedFourier p e).op_mem_unitaryGroup) i M h

theorem single_head_mass (n : Fin 5) (a : J → W → ℂ) (h : ∑ j, ketWeight p (a j) = 1) :
    MatrixTP (fun j => beforeTail p α ha h₀ k
      (singleHead (R := Unit) p α ha h₀ e (a j) n)) := by
  let b := FactoryInitialization.blockResource n
  refine (resource_tp p α ha h₀ e b a h).congr ?_
  intro j
  rw [resourceInput_eq]
  dsimp only [b]
  fin_cases n <;> rfl

theorem resource_wait_normal (z : FactoryResourceCoverage.Wait p α ha h₀ e)
    (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (z.branch p α ha h₀ e (M j))) := by
  obtain ⟨n, c, i, hi, hz⟩ := z.single_cut (R := Unit) p α ha h₀ e
  have ht := single_head_mass p α ha h₀ e n _ (wait_weight p e c i hi M h)
  refine Normal.congr p (corrected_normal (k := k) p α h₀ _ ht) ?_
  intro j f
  rw [funext (hz (M j))]
  rfl

end

/-!
## A forward-clock idle yields one complete local head channel

The location of a displaced idle depends only on the lane, the wire
and the number of already executed head gates. The right or left
unitary factor is therefore shared by all Kraus labels.
-/

section

local instance forwardWaitMassInst1 : Fintype TRef := inferInstance
local instance forwardWaitMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance forwardWaitMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance forwardWaitMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance forwardWaitMassInst5 : Fintype Work := inferInstance
local instance forwardWaitMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance forwardWaitMassInst7 : Fintype JunkI := inferInstance

variable {J : Type} [Fintype J]

open FTQCLean.CircuitGram FTQCLean.RecordedKraus
open FactoryPreliminaryInstrument
open AddressedFaultSupport (eval eval_unitary)

local notation "Spect" => Spectators Unit I p
local notation "Live" => PrivateRejectionFlags.LiveData Spect I p
local notation "H" => Head Unit I p
local notation "Bank" => PrivateRejectionFlags.Bank I p
local notation "Raw" => PrivateRejectionFlags.Raw I p
local notation "Pre" => WithPreBank Unit I p
local notation "In" => TailInput Unit I p
local notation "Grid" => RepeatedExtraction.Basis I I p
local notation "Lane" => PrivateRejectionFlags.Lane I p

local instance forwardWaitMassInst8 : Fintype H := inferInstance
local instance forwardWaitMassInst9 : Fintype Live := inferInstance
local instance forwardWaitMassInst10 : Fintype Pre := inferInstance
local instance forwardWaitMassInst11 : Fintype In := inferInstance
local instance forwardWaitMassInst12 : DecidableEq W := inferInstance
local instance forwardWaitMassInst13 : DecidableEq Spect := inferInstance
local instance forwardWaitMassInst14 : DecidableEq Live := inferInstance
local instance forwardWaitMassInst15 : DecidableEq H := inferInstance
local instance forwardWaitMassInst16 : DecidableEq Pre := inferInstance
local instance forwardWaitMassInst17 : DecidableEq TRef := inferInstance
local instance forwardWaitMassInst18 : DecidableEq In := inferInstance

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

local notation "DitOp" => Matrix D D ℂ
local notation "Src" => (zeroLabelCode α h₀ k : Set W)
local notation "Dual" => (reedSolomon α (Fintype.card I - k) : Set W)

open RecoveryComplementaryClock (corrected)
open RecoveryComplementaryEarly (recompile_elementaryTail)
open FactoryForwardClock (Wire resolved beforeTick)
open PreparedFactory.Schedule (HeadGate)
open FactoryGateIndex (HeadInput headFault)
open FactoryHeadCouplingCoverage (ForwardWait)
open AddressedOnsiteClock (project)

theorem resolved_complete (c : Dˣ) (n : ℕ) (s : Wire) (M : J → DitOp) (h : MatrixTP M) :
    ∃ (g : HeadGate) (T : J → Matrix (HeadInput p g) (HeadInput p g) ℂ),
      ForwardTP p g T ∧ ∀ j, resolved p c n s (M j) = headFault p g (T j) := by
  have hf := Matrix.mem_unitaryGroup_iff'.mp (weightedFourier_unitary p c)
  have hs := Matrix.mem_unitaryGroup_iff'.mp (ditSUM_unitary p)
  have hl := h.untouchedLeft D
  have hr := h.untouchedRight D
  cases s with
  | first =>
    by_cases hz : n = 0
    · exact ⟨.sum12, _, hr.follow hs, fun _ => by simp [resolved, hz, headFault]⟩
    by_cases hn : n ≤ 2
    · exact ⟨.firstFourier, _, h.follow hf, fun _ => by simp [resolved, hz, hn, headFault]⟩
    exact ⟨.firstFourier, _, h.start hf, fun _ => by simp [resolved, hz, hn, headFault]⟩
  | second =>
    by_cases hz : n = 0
    · exact ⟨.sum12, _, hl.follow hs, fun _ => by simp [resolved, hz, headFault]⟩
    exact ⟨.sum12, _, hl.start hs, fun _ => by simp [resolved, hz, headFault]⟩
  | third =>
    by_cases hz : n ≤ 1
    · exact ⟨.sum34, _, hr.follow hs, fun _ => by simp [resolved, hz, headFault]⟩
    by_cases hn : n ≤ 3
    · exact ⟨.thirdFourier, _, h.follow hf, fun _ => by simp [resolved, hz, hn, headFault]⟩
    exact ⟨.thirdFourier, _, h.start hf, fun _ => by simp [resolved, hz, hn, headFault]⟩
  | fourth =>
    by_cases hz : n ≤ 1
    · exact ⟨.sum34, _, hl.follow hs, fun _ => by simp [resolved, hz, headFault]⟩
    exact ⟨.sum34, _, hl.start hs, fun _ => by simp [resolved, hz, headFault]⟩

theorem forward_wait_normal (s : ForwardWait I) (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (s.branch p α ha h₀ e (M j))) := by
  cases s with
  | spare u i => exact early_payload p α ha h₀ e (.headSpare u) i M h
  | addressed u =>
    let w := polynomialFourierWeights p α ha h₀
    obtain ⟨g, T, ht, he⟩ := resolved_complete p (w u.lane)
      (project u.lane (beforeTick u.tick)).length u.wire M h
    refine Normal.congr p (corrected_normal (k := k) p α h₀ _
      (forward_tp p α ha h₀ e u.lane g T ht)) ?_
    intro j f
    have hu (v : W) : u.branch (R := Unit) p α ha h₀ e (M j) v =
        elementaryTail p Src (reedSolomon α (2 * k + 1)) v
          (beforeTailWithHeadFault p α ha h₀ e u.lane (headFault p g (T j))) := by
      rw [FactoryForwardClock.Slot.branch, u.head_eq (R := Unit) p α ha h₀ e, he j]
      rfl
    change _ = corrected (R := Unit) (k := k) p α h₀ (u.branch p α ha h₀ e (M j)) f
    rw [funext hu]

end

end

end FTQCLean.AharonovBenOr.FactoryMass

end

section

open Matrix Finset

/-!
## Channel completeness through the shared early prefix

The prefix occurrence proves that a private operation belongs to the
preliminary bank. A retained delay and an operating-lane idle have
different physical payloads and use their respective transport laws.
-/

namespace FTQCLean.AharonovBenOr.FactoryMass

open PreparedFactory
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] {k : ℕ}
  {J : Type} [Fintype J]

local notation "W" => (I → ZMod p)
local notation "D" => ZMod p
local notation "DitOp" => Matrix D D ℂ
local notation "TRef" => TailReference Unit I p
local notation "In" => TailInput Unit I p
local notation "Work" => TailOutput Unit I p
local notation "Probe" => PairedReplacement.Probe I p
local notation "Held" => PairedReplacement.Spectator TRef I p
local notation "Bank" => PairedReplacement.Bank I p

local instance earlyWaitMassInst1 : Fintype TRef := inferInstance
local instance earlyWaitMassInst2 : Fintype In := inferInstance
local instance earlyWaitMassInst3 : Fintype Bank := inferInstance
local instance earlyWaitMassInst4 : Fintype Held := inferInstance
local instance earlyWaitMassInst5 : Fintype Work := inferInstance
local instance earlyWaitMassInst6 : DecidableEq TRef := inferInstance
local instance earlyWaitMassInst7 : DecidableEq In := inferInstance
local instance earlyWaitMassInst8 : DecidableEq Bank := inferInstance
local instance earlyWaitMassInst9 : DecidableEq Held := FinalFactoryFault.finalDecEqRest p
local instance earlyWaitMassInst10 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

open FactoryWireClock (phase operation)
open FactoryWireCoverage (NativeWait)
open FactoryInitialization (Initializer)
open RecoveryComplementaryClock (earlyLabel corrected EarlyOccurrence originalSlice
  early_operation_label)

theorem private_birth_normal
    (z : FactoryPrivateBankClock.Wait p I ⊕ FactoryPrivateBankClock.HeldWait p I)
    (h : earlyLabel p (operation p (FactoryPrivateWireCoverage.occurrence p α ha h₀ e
      (z.elim (FactoryPrivateBankClock.Wait.tick p) (FactoryPrivateBankClock.HeldWait.tick p)))) =
      true) (M : J → DitOp) (hm : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      ((NativeWait.privateAllocation z : NativeWait p α ha h₀ e).branch p (M j))) := by
  rw [FactoryPrivateWireCoverage.operation_occurrence] at h
  rcases z with z | z
  · cases z with
    | preliminaryCopy s => exact pre_allocated_copy p α ha h₀ e s M hm
    | preliminaryWorkspace s => exact pre_allocated_work p α ha h₀ e s M hm
    | finalCopy s | finalWorkspace s =>
      simp [earlyLabel, phase, FactoryPrivateBankClock.Wait.tick,
        FactoryPrivateBankClock.initializer, Initializer.step] at h
  · cases z with
    | preData u z i => exact coupling_held_normal p α ha h₀ e (u.cut p) z i M hm
    | preOther u z i => exact early_payload p α ha h₀ e (.preliminary (u.cut p) z) i M hm
    | preFourth u i =>
      exact early_record p α ha h₀ e _ (.fourth i) M hm fun j =>
        FactoryHeldRecordClock.preliminaryAllocationBranch_terminal p α ha h₀ e u i (M j)
    | finalData u _ _ | finalRecord u _ =>
      cases u <;> simp [earlyLabel, phase, FactoryPrivateBankClock.HeldWait.tick,
        FactoryPrivateBankClock.initializer, Initializer.step] at h
    | finalProbe u i =>
      simp [earlyLabel, phase, FactoryPrivateBankClock.HeldWait.tick,
        FactoryPrivateBankClock.initializer, Initializer.step] at h

theorem private_run_normal
    (z : FactoryPrivateGateCoverage.Wait p (zeroLabelCode α h₀ k : Set W)
      (reedSolomon α (2 * k + 1) : Set W))
    (h : earlyLabel p (operation p (FactoryPrivateGateCoverage.occurrence p α ha h₀ e
      (z.tick p))) = true) (M : J → DitOp) (hm : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      (z.branch p α ha h₀ e (M j))) := by
  rw [FactoryPrivateGateCoverage.operation_occurrence] at h
  cases z with
  | preCopy s => exact preliminary_wait_normal p α ha h₀ e (.copy s) M hm
  | preCompiler s => exact preliminary_wait_normal p α ha h₀ e (.compiler s) M hm
  | preData u z i => exact coupling_held_normal p α ha h₀ e (u.heldCut p) z i M hm
  | preOther u z i => exact early_payload p α ha h₀ e (.preliminary (u.heldCut p) z) i M hm
  | preFourth u i =>
    exact early_record p α ha h₀ e _ (.fourth i) M hm fun j =>
      FactoryHeldRecordClock.preliminaryBranch_terminal p α ha h₀ e u i (M j)
  | finalCopy s | finalCompiler s | finalProbe s _ =>
    simp [earlyLabel, phase, FactoryPrivateGateCoverage.Wait.tick,
      FactoryPrivateGateCoverage.Tick.label] at h
  | finalData u _ _ | finalRecord u _ =>
    cases u <;> simp [earlyLabel, phase, FactoryPrivateGateCoverage.Wait.tick,
      FactoryPrivateGateCoverage.Tick.label] at h

theorem early_wait_normal (q : EarlyOccurrence p α ha h₀ e)
    (z : NativeWait p α ha h₀ e) (hz : z.occurrence p = (originalSlice p α ha h₀ e).at p q)
    (M : J → DitOp) (hm : MatrixTP M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀ (z.branch p (M j))) := by
  have h := early_operation_label p α ha h₀ e q
  rw [← hz] at h
  cases z with
  | resource s => exact resource_wait_normal p α ha h₀ e s M hm
  | forward s => exact forward_wait_normal p α ha h₀ e s M hm
  | privateAllocation s => exact private_birth_normal p α ha h₀ e s h M hm
  | privateProgram s => exact private_run_normal p α ha h₀ e s h M hm
  | coupling s =>
    cases s with
    | addressed u => exact coupling_wait_normal p α ha h₀ e (.idle u) M hm
    | held u z i => exact early_payload p α ha h₀ e (.coupling u z) i M hm
    | record u z =>
      exact early_record p α ha h₀ e _ (z.record p) M hm fun j =>
        FactoryCouplingRecordClock.branch_terminal p α ha h₀ e u z (M j)
  | inverse _ s _ => exact inverse_wait_normal p α ha h₀ e s M hm
  | scratch s =>
    rw [NativeWait.occurrence, FactorySelectionCoverage.scratch_operation] at h
    simp [earlyLabel, phase] at h
  | selection s =>
    rw [NativeWait.occurrence, FactorySelectionCoverage.selection_operation] at h
    simp [earlyLabel, phase] at h
  | terminal s =>
    change earlyLabel p (operation p
      (FactoryWireCoverage.terminalOccurrence p α ha h₀ e (s.tick p))) = true at h
    rw [FactoryWireCoverage.terminalOccurrence_operation] at h
    have hfalse (v : FactoryTerminalClock.Tick I) : earlyLabel p (v.step p) = false := by
      cases v <;> rfl
    rw [hfalse] at h
    contradiction

end

end FTQCLean.AharonovBenOr.FactoryMass

/-!
## Every live delay is normalized from its own one-dit channel

The source program and all flag and work outcomes are now determined
by local payloads at the active gates and the in-lifetime waits.
There is no separate normalization certificate for the factory.
-/

namespace FTQCLean.AharonovBenOr.FactoryMass

open PreparedFactory
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] {k : ℕ}
  {J : Type} [Fintype J]

local notation "W" => (I → ZMod p)
local notation "D" => ZMod p
local notation "DitOp" => Matrix D D ℂ
local notation "TRef" => TailReference Unit I p
local notation "In" => TailInput Unit I p
local notation "Work" => TailOutput Unit I p
local notation "Probe" => PairedReplacement.Probe I p
local notation "Held" => PairedReplacement.Spectator TRef I p
local notation "Bank" => PairedReplacement.Bank I p

local instance idleMassInst1 : Fintype TRef := inferInstance
local instance idleMassInst2 : Fintype In := inferInstance
local instance idleMassInst3 : Fintype Bank := inferInstance
local instance idleMassInst4 : Fintype Held := inferInstance
local instance idleMassInst5 : Fintype Work := inferInstance
local instance idleMassInst6 : DecidableEq TRef := inferInstance
local instance idleMassInst7 : DecidableEq In := inferInstance
local instance idleMassInst8 : DecidableEq Bank := inferInstance
local instance idleMassInst9 : DecidableEq Held := FinalFactoryFault.finalDecEqRest p
local instance idleMassInst10 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

open FactoryWireClock (Occurrence Wire)
open RecoveryComplementaryFactory (nativeSegments)
open RecoveryComplementaryWaitCoverage (Placement)

theorem placement_normal {t : Occurrence p ((nativeSegments p α ha h₀ e).steps p)}
    {w : Wire p I} {A : DitOp → W → Matrix Work Unit ℂ}
    (z : Placement p α ha h₀ e t w A) (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => A (M j)) := by
  cases z with
  | early q s hz => exact early_wait_normal p α ha h₀ e q s hz M h
  | allocation _ s _ => exact allocation_wait_normal p α ha h₀ e s M h
  | program _ s _ => exact program_wait_normal p α ha h₀ e s M h
  | selection s => exact selection_wait_normal p α ha h₀ e s M h
  | terminal s => exact terminal_wait_normal p α ha h₀ e s M h

end

end FTQCLean.AharonovBenOr.FactoryMass

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open FactoryMass

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  (b : Bool)

abbrev DelayDevice (p : ℕ) [Fact p.Prime] :=
  LocalProgram (Matrix (ZMod p) (ZMod p) ℂ) (fun {_} _ => MatrixTP)

/-- One hardware interface for every active or idle operation.
All input and output types are inferred from the physical address. -/
def LocalDevice : f.Internal b → Type 1
  | .inl i => f.ActiveDevice b i
  | .inr _ => DelayDevice p

open PreparedFactory FactoryInstrumentBoundary

local instance delayRecordPre : Fintype (PreBank I p) := inferInstance
local instance delayRecordProbe : Fintype (PairedReplacement.Probe I p) := inferInstance
local instance delayRecordBank : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance delayRecordJunk : Fintype (Junk I p) := inferInstance
local instance delayRecordFinite : Fintype (Records I p) := inferInstance

variable [Nonempty I] (hp : 0 < f.degree)

def idleChannel (i : f.Idle b) (d : DelayDevice p) : f.CutChannel b hp (.inr i) :=
  f.channelOfNormal b hp (.inr i) (J := d.Label) d.ops
    (placement_normal p f.points f.inj f.nz (f.seeds b) (f.idleRun_placement b hp i)
      d.ops d.complete)

def localChannel : (i : f.Internal b) → f.LocalDevice b i → f.CutChannel b hp i
  | .inl i, d => f.activeChannel b hp i d
  | .inr i, d => f.idleChannel b hp i d

abbrev Hardware := Components (f.LocalDevice b) I p

def hardwarePorts (d : f.Hardware b) : f.EveryPort b hp where
  cuts i := f.localChannel b hp i (d.cuts i)
  rotation := d.rotation
  complete := d.complete
  damaged := d.damaged

def hardwareTable (d : f.Hardware b) : SourceTable (f.targetCode b) (f.FullPort b) :=
  f.table b hp (f.hardwarePorts b hp d)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

end
