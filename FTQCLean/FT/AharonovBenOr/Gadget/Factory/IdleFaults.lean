/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.AddressedIdle
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.PairSelection
import QICLean.ManyBody.Sites.Placement.PlaceAlong
import Mathlib.Data.ZMod.Basic

/-!
# Idle faults and initializers of the private banks

Waits in the private copy and selection stages, and faulty initializers absorbed by the first gate
on their wire.
-/

/-!
## Absorbing a faulty qudit initializer at first touch

The gate prefix commutes with the local input operator. Right
multiplication at the first touching gate preserves its declared ports.
The column identity exposes the arbitrary initialized ket explicitly.
-/

section

open Matrix ManyBody

namespace FTQCLean.AharonovBenOr.FactoryInitialization

open AddressedFaultSupport (Gate eval eval_append)

variable {I G : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [NeZero p]

abbrev Word (I : Type) (p : ℕ) := I → ZMod p

abbrev Op (I : Type) (p : ℕ) := Matrix (Word I p) (Word I p) ℂ

abbrev DitGate (I : Type) (p : ℕ) [Fintype I] [DecidableEq I] [NeZero p] :=
  Gate (fun _ : I => ZMod p)

/-- On the blank input column the operator supplies an arbitrary
one-dit ket, for one fixed output of the initializer's environment. -/
noncomputable def inputOp (s : I) (a : ZMod p → ℂ) : Op I p :=
  placeAt s (Matrix.of fun i j : ZMod p => if j = 0 then a i else 0)

/-- Literal amplitudes obtained by initializing the selected blank
dit while retaining every other input coordinate. -/
theorem initializedColumn (U : Op I p) (s : I) (a : ZMod p → ℂ)
    (y x : Word I p) (hx : x s = 0) :
    (U * inputOp p s a) y x = ∑ b, U y (Function.update x s b) * a b := by
  classical
  let B : Matrix (ZMod p) (ZMod p) ℂ := Matrix.of fun i j => if j = 0 then a i else 0
  have ht : (placeAt (X := fun _ : I => ZMod p) s B)ᵀ = placeAt s Bᵀ := by
    ext u v
    rw [Matrix.transpose_apply, placeAt_apply, placeAt_apply, Matrix.transpose_apply]
    congr 1
    exact propext ⟨fun h _ hi => (h _ hi).symm, fun h _ hi => (h _ hi).symm⟩
  change (U * placeAt (X := fun _ : I => ZMod p) s B) y x = _
  rw [← Matrix.transpose_apply (M := U * placeAt (X := fun _ : I => ZMod p) s B),
    Matrix.transpose_mul, ht]
  change (placeAt s Bᵀ *ᵥ fun z => U y z) x = _
  rw [placeAt_mulVec_apply]
  simp only [Matrix.transpose_apply, B, Matrix.of_apply, hx, ite_true, mul_comm]

/-- A witness carries the real chronological cut and all port facts
needed to move an initialization operator to the named gate. -/
structure FirstTouch (address : G → DitGate I p) (gs : List G) (s : I) where
  before : List G
  gate : G
  after : List G
  cut : gs = before ++ gate :: after
  touches : s ∈ (address gate).ports
  untouched : ∀ g ∈ before, s ∉ (address g).ports

/-- A wire that occurs in the addressed list has a first touch. -/
theorem FirstTouch.exists_of_mem (address : G → DitGate I p) (gs : List G) (s : I)
    (h : ∃ g ∈ gs, s ∈ (address g).ports) : Nonempty (FirstTouch p address gs s) := by
  obtain ⟨before, gate, after, hcut, ht, untouched⟩ :=
    AddressedIdle.exists_first_touch address gs s h
  exact ⟨⟨before, gate, after, hcut, ht, untouched⟩⟩

variable {p} {address : G → DitGate I p} {gs : List G} {s : I}

/-- Right multiplication at the first touching gate implements the
faulty initializer on its original wire. -/
noncomputable def FirstTouch.replacement (f : FirstTouch p address gs s)
    (a : ZMod p → ℂ) : Op I p :=
  (address f.gate).op * inputOp p s a

theorem FirstTouch.replacement_supported (f : FirstTouch p address gs s) (a : ZMod p → ℂ) :
    f.replacement a ∈ ManyBody.supportedOperators (fun _ : I => ZMod p) (address f.gate).ports := by
  exact mul_mem (address f.gate).supported
    (ManyBody.supportedOperators_mono (Finset.singleton_subset_iff.mpr f.touches)
      (ManyBody.placeAt_mem_supportedOperators _ _))

/-- A supported input operator reaches the first gate on its site
with the earlier disjoint gates unchanged. -/
theorem FirstTouch.eval_prepend (f : FirstTouch p address gs s) (E : Op I p)
    (hE : E ∈ ManyBody.supportedOperators (fun _ : I => ZMod p) {s}) :
    eval (gs.map address) * E =
      eval (f.after.map address) * ((address f.gate).op * E) * eval (f.before.map address) := by
  have hcut := congrArg (fun l : List G => eval (l.map address)) f.cut
  rw [hcut, List.map_append, List.map_cons, eval_append, eval]
  simp only [Matrix.mul_assoc]
  rw [(AddressedIdle.commute_gap address f.before hE f.untouched).eq]

/-- Equality of the entire circuit operators for the initialized input
operator, with the original dirty output retained. -/
theorem FirstTouch.eval_replacement (f : FirstTouch p address gs s) (a : ZMod p → ℂ) :
    eval (gs.map address) * inputOp p s a =
      eval (f.after.map address) * f.replacement a * eval (f.before.map address) :=
  f.eval_prepend (inputOp p s a) (ManyBody.placeAt_mem_supportedOperators _ _)

end FTQCLean.AharonovBenOr.FactoryInitialization

end

section

open Matrix

namespace FTQCLean.AharonovBenOr.FactoryInitialization

open AddressedFaultSupport (eval)

/-!
## Faulty initialization of the private copy banks

Each resident copy wire first meets the SUM for its own labelled visit.
The initialized columns include all source and resident raw outputs.
-/

section

open RepeatedExtraction (Basis Site wordBasis addressedExtraction extractionGate faultColumns)
open PreparedFactory

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable (p : ℕ) [Fact p.Prime]

/-- Port assignment for the concrete visits in a broadcast list. -/
abbrev copyGate (v : J × I) : DitGate (Site I J) p :=
  (extractionGate (p := p) v).addressed

/-- The copy at a resident wire's own visit is the unique gate that
touches that resident wire, although its source port can have other uses. -/
theorem copyGate_touches (v w : J × I) :
    (some v.1, v.2) ∈ (copyGate p w).ports ↔ v = w := by
  rcases v with ⟨j, i⟩
  rcases w with ⟨k, l⟩
  simp [copyGate, extractionGate, FeedbackGate.addressed, FeedbackGate.ports]

/-- The labelled visit gives a chronological cut with no earlier use
of the resident wire. -/
noncomputable def copyFirstTouch (visits : List (J × I)) (v : J × I) (hv : v ∈ visits) :
    FirstTouch p (copyGate p) visits (some v.1, v.2) :=
  Classical.choice (FirstTouch.exists_of_mem p (copyGate p) visits _
    ⟨v, hv, (copyGate_touches p v v).mpr rfl⟩)

/-- Actual copy columns obtained by putting the supplied ket on one
fresh resident wire and zero on all other copy wires. The source is
arbitrary, so the equality also applies under a reference lift. -/
noncomputable def initializedCopyColumns (visits : List (J × I)) (v : J × I)
    (a : ZMod p → ℂ) : Matrix (Word I p × (J → Word I p)) (Word I p) ℂ :=
  let U : Op (Site I J) p := eval (addressedExtraction visits) * inputOp p (some v.1, v.2) a
  Matrix.of fun y x => U (wordBasis.symm y) (wordBasis.symm (x, 0))

/-- These are the full native faulty copy columns on the dirty input,
including every generated word after the entire scheduled broadcast. -/
theorem initializedCopyColumns_eq (visits : List (J × I)) (v : J × I)
    (a : ZMod p → ℂ) (f : FirstTouch p (copyGate p) visits (some v.1, v.2)) :
    initializedCopyColumns p visits v a = faultColumns f.before f.after (f.replacement a) := by
  ext y x
  simp only [initializedCopyColumns, faultColumns, Matrix.of_apply, addressedExtraction,
    RepeatedExtraction.extractionSchedule, List.map_map, Function.comp_def]
  exact congrArg (fun M : Op (Site I J) p => M (wordBasis.symm y) (wordBasis.symm (x, 0)))
    (f.eval_replacement a)

/-- The same preliminary cut consumed by the full factory branch,
with the original copy and predicate bank outputs retained. -/
noncomputable def preliminaryCopyInitialization (v : I × I) (a : ZMod p → ℂ) :
    PreliminaryCopyCut (I := I) p :=
  let f := copyFirstTouch p (PrivateRejectionFlags.visits I) v (PrivateRejectionFlags.visits_all v)
  ⟨f.before, f.gate, f.after, f.cut, f.replacement a, f.replacement_supported a⟩

/-- The same final paired cut consumed by the whole factory branch. -/
noncomputable def finalCopyInitialization (v : I × (Bool × I)) (a : ZMod p → ℂ) :
    FinalFactoryFault.CopyCut (I := I) p :=
  let f := copyFirstTouch p (PairedReplacement.visits I) v (by simp [PairedReplacement.visits])
  ⟨f.before, f.gate, f.after, f.cut, f.replacement a, f.replacement_supported a⟩

theorem preliminaryCopyInitialization_eq (v : I × I) (a : ZMod p → ℂ) :
    let f := preliminaryCopyInitialization p v a
    initializedCopyColumns p (PrivateRejectionFlags.visits I) v a =
      faultColumns f.before f.after f.replacement :=
  initializedCopyColumns_eq p _ _ _ _

theorem finalCopyInitialization_eq (v : I × (Bool × I)) (a : ZMod p → ℂ) :
    let f := finalCopyInitialization p v a
    initializedCopyColumns p (PairedReplacement.visits I) v a =
      faultColumns f.before f.after f.replacement :=
  initializedCopyColumns_eq p _ _ _ _

/-- The same equality for the actual preliminary factory columns
with an arbitrary live reference. The generated raw bank is retained. -/
theorem preliminaryCopyInitialization_withReference {R : Type} [DecidableEq R]
    (v : I × I) (a : ZMod p → ℂ) (y : PrivateRejectionFlags.Input R I p ×
      PrivateRejectionFlags.Raw I p) (x : PrivateRejectionFlags.Input R I p) :
    let f := preliminaryCopyInitialization p v a
    (1 : Matrix R R ℂ) y.1.1 x.1 *
      initializedCopyColumns p (PrivateRejectionFlags.visits I) v a (y.1.2, y.2) x.2 =
      PrivateRejectionFlags.replacementColumns p R f.before f.after f.replacement y x := by
  rw [preliminaryCopyInitialization_eq]
  rfl

/-- The final factory lift also retains the arbitrary reference and all
raw words from the copy columns with the initialized target. -/
theorem finalCopyInitialization_withReference {R : Type} [DecidableEq R]
    (v : I × (Bool × I)) (a : ZMod p → ℂ)
    (y : PairedReplacement.Input R I p × (I → PairedReplacement.Probe I p))
    (x : PairedReplacement.Input R I p) :
    (1 : Matrix (PairedReplacement.Live R I p) (PairedReplacement.Live R I p) ℂ) y.1.1 x.1 *
      initializedCopyColumns p (PairedReplacement.visits I) v a (y.1.2, y.2) x.2 =
      FinalFactoryFault.copyColumnsWithFault p (finalCopyInitialization p v a) y x := by
  rw [finalCopyInitialization_eq]
  rfl

end

/-!
## Initialization of the controlled-swap scratch

This fault occurs after the paired predicate has produced its flags.
The actual elementary swap gate absorbs the initialized input, and
the recorded result includes any dirty output scratch.
-/

section

open ElementaryReplacement (coordinates)
open PreparedFactory
open FactoryProbes (Word)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

private noncomputable def scratchFirstTouch (i : I) :
    FirstTouch p id (ElementarySwap.addressedSteps p (coordinates I)) (i, none) :=
  Classical.choice (FirstTouch.exists_of_mem p id _ _
    (ElementarySwap.addressedSteps_touches_scratch p (coordinates I) i (by simp [coordinates])))

/-- This cut uses the literal first gate on the scratch, in the actual
coordinate ordering of the existing swap schedule. -/
noncomputable def swapScratchInitialization (i : I) (a : ZMod p → ℂ) :
    FinalFactoryFault.SwapCut (I := I) p :=
  let f := scratchFirstTouch p i
  ⟨f.before, f.gate, f.after, f.cut, f.replacement a, f.replacement_supported a⟩

/-- Insert the dirty scratch at the blank attachment inside the
actual swap stage, followed by the literal ideal swap and report.
The operator identity proves equality of the whole recorded branch. -/
theorem swapScratchInitialization_eq (C D : Set (Word I p)) (i : I)
    (a : ZMod p → ℂ) (report : Word I p) :
    FinalFactoryFault.swapBranchWithProgram (R := R) p C D
      (eval (ElementarySwap.addressedSteps p (coordinates I)) * inputOp p (i, none) a) report =
    FinalFactoryFault.branch p C D (.swap (swapScratchInitialization p i a)) report := by
  rw [FinalFactoryFault.branch_swap_eq_program]
  have h := (scratchFirstTouch p i).eval_replacement a
  rw [List.map_id, List.map_id, List.map_id] at h
  rw [h]
  rfl

end

end FTQCLean.AharonovBenOr.FactoryInitialization

end

/-!
## Clocked idle faults in the private copy and selection stages

The copy stages start after the raw bank allocation and end before the
predicate work allocation. The selection stage starts after scratch
allocation and ends before the terminal delay and flag readout.

Within each stage there is one active gate per tick. The declared live
sites in the addressed register are all present throughout that stage.
A single idle fault is an arbitrary one-wire operator at a fixed
environment index. Its relocation preserves the raw and dirty outputs
and gives an exact replacement already supported by the factory logic.
The spectator output rule below applies once the only remaining
operations act on the other tensor factor.
-/

section

open Matrix ManyBody
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactoryClockedIdle

open AddressedIdle (clock Slot)
open AddressedFaultSupport (eval)
open FactoryInitialization (copyGate copyGate_touches)
open RepeatedExtraction (Basis Site Word wordBasis faultColumns addressedExtraction)
open PreparedFactory (PreliminaryCopyCut)
open ElementaryReplacement (coordinates)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable (p : ℕ) [Fact p.Prime]

/-- A slot of the allocated copy stage. Every original source dit and
every fresh resident raw dit is in the live set. -/
abbrev CopySlot (visits : List (J × I)) :=
  Slot Finset.univ (copyGate p) visits

/-- The copy stage's native gate list, expanded with all declared idles. -/
noncomputable def copyClock (visits : List (J × I)) :=
  clock Finset.univ (addressedExtraction (p := p) visits)

theorem copyClock_ideal (visits : List (J × I)) :
    eval (copyClock p visits) = eval (addressedExtraction (p := p) visits) :=
  AddressedIdle.eval_clock _ _

/-- The labelled clock uses the original extraction gates and their ports. -/
theorem copy_address (visits : List (J × I)) :
    addressedExtraction (p := p) visits = visits.map (copyGate p) := by
  simp [addressedExtraction, RepeatedExtraction.extractionSchedule, Function.comp_def]

/-- An exhaustive copy list touches every live raw wire at its own visit.
Each source wire is touched at least once if the clock has a tick. -/
theorem copySlot_touched {visits : List (J × I)} (hvisits : ∀ v, v ∈ visits)
    (j : CopySlot p visits) :
    ∃ v ∈ visits, j.wire ∈ (copyGate p v).ports := by
  rcases h : j.wire with ⟨lane, i⟩
  cases lane with
  | none =>
    let v := (visits[j.tick.val].1, i)
    refine ⟨v, hvisits v, ?_⟩
    simp [v, copyGate, RepeatedExtraction.extractionGate, FeedbackGate.addressed,
      FeedbackGate.ports]
  | some lane =>
    exact ⟨(lane, i), hvisits _, h ▸ ((copyGate_touches p (lane, i) (lane, i)).mpr rfl)⟩

/-- The physical copy-stage columns with the selected idle replaced and
every raw wire initially blank. The output retains all raw lanes. -/
noncomputable def copyIdleColumns {visits : List (J × I)} (j : CopySlot p visits)
    (E : Matrix (Basis I J p) (Basis I J p) ℂ) :
    Matrix (Word I p × (J → Word I p)) (Word I p) ℂ :=
  Matrix.of fun y x => j.run E (wordBasis.symm y) (wordBasis.symm (x, 0))

/-- The whole physical position, including its dirty output in the copy
bank, is exactly one supported replacement at an original SUM. -/
theorem copyIdleColumns_eq {visits : List (J × I)} (hvisits : ∀ v, v ∈ visits)
    (j : CopySlot p visits) (E : Matrix (Basis I J p) (Basis I J p) ℂ)
    (hE : E ∈ ManyBody.supportedOperators (fun _ : Site I J => ZMod p) {j.wire}) :
    ∃ r : AddressedIdle.Replacement (copyGate p) visits,
      copyIdleColumns p j E = faultColumns r.before r.after r.op := by
  obtain ⟨r, hr⟩ := j.relocate hE (copySlot_touched p hvisits j)
  refine ⟨r, ?_⟩
  unfold copyIdleColumns faultColumns
  rw [copy_address, copy_address, ← hr]
  rfl

abbrev PreliminarySlot (I : Type) [Fintype I] [DecidableEq I] :=
  CopySlot (I := I) (J := I) p (PrivateRejectionFlags.visits I)

abbrev FinalSlot (I : Type) [Fintype I] [DecidableEq I] :=
  CopySlot (I := Bool × I) (J := I) p (PairedReplacement.visits I)

/-- Transport the actual preliminary idle through the factory's
reference lift. The equality attaches the physical private predicate
bank and all later gates by ordinary matrix composition. -/
theorem preliminaryCopy_withReference {R : Type} [DecidableEq R]
    (j : PreliminarySlot p I) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    let E := ManyBody.placeAt (X := fun _ : Site I I => ZMod p) j.wire K
    ∃ r : PreliminaryCopyCut (I := I) p,
      ∀ (y : PrivateRejectionFlags.Input R I p × PrivateRejectionFlags.Raw I p)
        (x : PrivateRejectionFlags.Input R I p),
        (1 : Matrix R R ℂ) y.1.1 x.1 *
          copyIdleColumns p j E (y.1.2, y.2) x.2 =
        PrivateRejectionFlags.replacementColumns p R r.before r.after r.replacement y x := by
  dsimp only
  have hE := ManyBody.placeAt_mem_supportedOperators
    (X := fun _ : Site I I => ZMod p) j.wire K
  obtain ⟨r, hr⟩ := copyIdleColumns_eq p PrivateRejectionFlags.visits_all j _ hE
  refine ⟨⟨r.before, r.gate, r.after, r.cut, r.op, r.supported⟩, ?_⟩
  intro y x
  rw [hr]
  rfl

/-- The actual final paired-copy slot lifts with both data blocks and the
reference untouched through this stage. Predicate flags are computed
from its physical dirty copies by the same subsequent circuit. -/
theorem finalCopy_withReference {R : Type} [DecidableEq R]
    (j : FinalSlot p I) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    let E := ManyBody.placeAt (X := fun _ : Site (Bool × I) I => ZMod p) j.wire K
    ∃ r : FinalFactoryFault.CopyCut (I := I) p,
      ∀ (y : PairedReplacement.Input R I p × (I → PairedReplacement.Probe I p))
        (x : PairedReplacement.Input R I p),
        (1 : Matrix (PairedReplacement.Live R I p) (PairedReplacement.Live R I p) ℂ)
          y.1.1 x.1 * copyIdleColumns p j E (y.1.2, y.2) x.2 =
        FinalFactoryFault.copyColumnsWithFault p r y x := by
  dsimp only
  obtain ⟨r, hr⟩ := copyIdleColumns_eq p (fun _ => by simp [PairedReplacement.visits])
    j _ (ManyBody.placeAt_mem_supportedOperators
      (X := fun _ : Site (Bool × I) I => ZMod p) j.wire K)
  refine ⟨⟨r.before, r.gate, r.after, r.cut, r.op, r.supported⟩, ?_⟩
  intro y x
  rw [hr]
  rfl

/-- Slots on both data blocks, flags and scratch in the elementary
replacement stage after all scratch has been allocated. -/
abbrev SwapSlot (I : Type) [Fintype I] [DecidableEq I] :=
  Slot (X := fun _ : ElementarySwap.Site I => ZMod p) Finset.univ id
    (ElementarySwap.addressedSteps p (coordinates I))

/-- The selected idle uses the actual swap work register, and the
reported flag and the discarded-choice block remain in the branch. -/
theorem swapIdle_withReference {R : Type} [Fintype R] [DecidableEq R]
    (j : SwapSlot p I) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (C D : Set (Word I p)) :
    let E := ManyBody.placeAt (X := fun _ : ElementarySwap.Site I => ZMod p) j.wire K
    ∃ r : FinalFactoryFault.SwapCut (I := I) p, ∀ (f : Word I p),
      FinalFactoryFault.swapBranchWithProgram (R := R) p C D (j.run E) f =
      FinalFactoryFault.branch p C D (.swap r) f := by
  let E := ManyBody.placeAt (X := fun _ : ElementarySwap.Site I => ZMod p) j.wire K
  change ∃ r : FinalFactoryFault.SwapCut (I := I) p, ∀ f,
    FinalFactoryFault.swapBranchWithProgram (R := R) p C D (j.run E) f =
      FinalFactoryFault.branch p C D (.swap r) f
  have hi : j.wire.1 ∈ coordinates I := by simp [coordinates]
  have ht := ElementarySwap.addressedSteps_touches p (coordinates I) j.wire.1 hi j.wire.2
  have hE : E ∈ ManyBody.supportedOperators (fun _ : ElementarySwap.Site I => ZMod p)
      {j.wire} := ManyBody.placeAt_mem_supportedOperators _ _
  obtain ⟨r, hr⟩ := j.relocate hE ht
  refine ⟨⟨r.before, r.gate, r.after, r.cut, r.op, r.supported⟩, ?_⟩
  intro f
  rw [FinalFactoryFault.branch_swap_eq_program]
  have hr' : eval r.after * r.op * eval r.before = j.run E := by
    simpa [AddressedIdle.Replacement.run] using hr
  rw [hr']

end FTQCLean.AharonovBenOr.FactoryClockedIdle

namespace FTQCLean.AharonovBenOr.FactoryClockedIdle

open PreparedFactory
open PairedReplacement (Spectator splitFlags)
open RepeatedExtraction (Word)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => Word I p
local notation "Held" => Spectator (TailReference R I p) I p

local instance : Fintype (PreBank I p) := inferInstance
local instance : Fintype (TailReference R I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (TailOutput R I p) := inferInstance
local instance : Fintype (PairedReplacement.LaneSite I p) := inferInstance

local instance : Fintype {z : PairedReplacement.LaneSite I p //
    z ≠ PrivateRejectionFlags.flagSite p} := inferInstance

local instance : Fintype (PairedReplacement.SpareBank I p) := inferInstance
local instance : Fintype Held := inferInstance

/-- The boundary operator for a fault on a wire held throughout selection.
This embedding preserves the active data, flag and scratch coordinates.
The held block includes the pair of probes and nonflag work. -/
noncomputable def heldOutputOp (E : Matrix Held Held ℂ) :
    Matrix (TailOutput R I p) (TailOutput R I p) ℂ :=
  FactoryProbes.lift E (FinalFactoryFault.registers p |>.trans (Equiv.prodComm _ _))
    (FinalFactoryFault.registers p |>.trans (Equiv.prodComm _ _))

omit [Fintype R] [DecidableEq R] in
/-- A held operator has no matrix entry between different physical
flag words. The same property applies to every partial readout. -/
theorem heldOutput_offFlag (E : Matrix Held Held ℂ) (y x : TailOutput R I p)
    (h : PairedReplacement.flags p y.1.2 ≠ PairedReplacement.flags p x.1.2) :
    heldOutputOp p E y x = 0 := by
  have hactive : (FinalFactoryFault.registers p y).1 ≠ (FinalFactoryFault.registers p x).1 :=
    fun he => h (congrArg (fun a : W × (W × W) × W => a.2.1.1) he)
  change E (FinalFactoryFault.registers p y).2 (FinalFactoryFault.registers p x).2 *
    (1 : Matrix (W × (W × W) × W) (W × (W × W) × W) ℂ)
      (FinalFactoryFault.registers p y).1 (FinalFactoryFault.registers p x).1 = 0
  rw [Matrix.one_apply_ne hactive, mul_zero]

/-- A held fault can be moved through the actual final flag projection.
Its row and column have the same active coordinates whenever its
entry is nonzero, even if held records are changed. -/
theorem heldOutput_commutes_report (E : Matrix Held Held ℂ) (f : W) :
    Commute (FinalFactoryFault.projectReport (R := TailReference R I p) p f)
      (heldOutputOp p E) := by
  let : DecidableEq (TailOutput R I p) := FinalFactoryFault.finalDecEqWork p
  apply Matrix.ext
  intro y x
  rw [FinalFactoryFault.projectReport, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : PairedReplacement.flags p y.1.2 = PairedReplacement.flags p x.1.2
  · rw [h, mul_comm]
  · rw [heldOutput_offFlag p E y x h, mul_zero, zero_mul]

omit [Fintype R] [DecidableEq R] in
/-- The listed row of the physical factory is unchanged by rewriting it
in the exact active/held register decomposition of the replacement. -/
private theorem held_output_row (x : W) (v : (W × W) × W) (s : Held) :
    (FinalFactoryFault.registers p).symm ((x, v), s) =
      selectedOutputRow p s.1.1 v.1.2 s.1.2 ((splitFlags p).symm (s.2, v.1.1)) v.2 x := rfl

omit [DecidableEq R] in
/-- A physical held-register operator changes only the coefficient of
each fixed selected-word slice. -/
theorem heldOutput_factor (S : W → ℂ) (M : TailOutput R I p → ℂ)
    (E : Matrix Held Held ℂ) (v : (W × W) × W) (s : Held)
    (h : ∀ t : Held, ∃ c : ℂ,
      (fun x => M ((FinalFactoryFault.registers p).symm ((x, v), t))) = c • S) :
    ∃ c : ℂ, (fun x => (heldOutputOp p E *ᵥ M)
      ((FinalFactoryFault.registers p).symm ((x, v), s))) = c • S := by
  classical
  choose coeff hcoeff using h
  refine ⟨∑ t, E s t * coeff t, ?_⟩
  funext x
  rw [heldOutputOp, FactoryProbes.lift_mulVec_fiber]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodComm_apply,
    Equiv.symm_trans_apply, Equiv.prodComm_symm, Prod.swap, Matrix.mulVec, dotProduct]
  change (∑ t, E s t * M ((FinalFactoryFault.registers p).symm ((x, v), t))) = _
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [congrFun (hcoeff t) x]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- A held wire can be transported to the end of selection and flag
readout by `AddressedIdle.spectator_boundary`. This boundary disturbance
can change the retained records, but the selected ket stays proportional
to the prepared zero-label ket at each record. The operator on the held
register may be arbitrary, in particular a one-wire local Kraus map. -/
theorem heldOutput_selectedScalar (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (E : Matrix Held Held ℂ) (ψ : R → ℂ) (f : W) (v : (W × W) × W) (s : Held) :
    ∃ c : ℂ, (fun x => (heldOutputOp p E *ᵥ (nativeFactoryBranch p R α ha h₀ e 0 f *ᵥ ψ))
      ((FinalFactoryFault.registers p).symm ((x, v), s))) =
      c • syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
  classical
  let M := nativeFactoryBranch p R α ha h₀ e 0 f *ᵥ ψ
  let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
  have h (t : Held) : ∃ c : ℂ,
      (fun x => M ((FinalFactoryFault.registers p).symm ((x, v), t))) = c • S := by
    simpa only [held_output_row] using
      ideal_selectedScalar p α ha h₀ e hm ψ
        ⟨f, t.1.1, v.1.2, t.1.2, (splitFlags p).symm (t.2, v.1.1), v.2⟩
  exact heldOutput_factor p S M E v s h

end FTQCLean.AharonovBenOr.FactoryClockedIdle

end
