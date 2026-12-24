/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Accuracy

/-!
# Normalization at the gates of the factory head

Trace preservation of a local channel propagates through the factory circuit, for the early births,
the preliminary compiler and the four-word head.
-/

/-!
## One physical placement for an entire idle channel

First select a schedule occurrence and a waiting wire. The placement
is fixed before choosing the local Kraus matrix. In particular a sum
over environments keeps one prefix and one suffix.
-/

section

open Matrix

namespace FTQCLean.AharonovBenOr.RecoveryComplementaryWaitCoverage

open PreparedFactory FactoryProbes FactoryOutputRecovery
open FactoryWireClock
open RecoveryComplementaryFactory (nativeSegments terminalPrefix)
open RecoveryComplementaryClock (originalSlice recompiledSlice EarlyOccurrence)

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] {k : ℕ}
  {R : Type} [Fintype R] [DecidableEq R]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "Out" => TailOutput R I p

inductive Placement (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) :
    Occurrence p ((nativeSegments p α ha h₀ e).steps p) → Wire p I →
      (DitOp → W → Matrix Out R ℂ) → Prop
  | early (q : EarlyOccurrence p α ha h₀ e)
      (z : FactoryWireCoverage.NativeWait p α ha h₀ e)
      (hz : z.occurrence p = (originalSlice p α ha h₀ e).at p q) :
      Placement α ha h₀ e ((recompiledSlice p α ha h₀ e).at p q) (z.wire p)
        (fun K => RecoveryComplementaryClock.corrected (k := k) p α h₀ (z.branch p K))
  | allocation (t : FactoryTailChronology.AllocationTick p I)
      (q : RecoveryComplementaryHeldWait.Allocation I p) (hq : q.tick p = .inr t) :
      Placement α ha h₀ e (RecoveryComplementaryHeldWait.occurrence p α ha h₀ e t)
        (q.wire p) (RecoveryComplementaryHeldWait.factoryBranch p α ha h₀ e q)
  | program (t : RecoveryComplementaryProgramWait.ComplementaryTick p α h₀ k)
      (q : RecoveryComplementaryProgramWait.ProgramWait p
        (zeroLabelCode α h₀ k : Set W) (reedSolomon α (Fintype.card I - k) : Set W))
      (hq : (q.original p).tick p = .inr t) :
      Placement α ha h₀ e (RecoveryComplementaryProgramWait.occurrence p α ha h₀ e t)
        ((q.original p).wire p) (RecoveryComplementaryProgramWait.factoryBranch p α ha h₀ e q)
  | selection (q : RecoveryComplementarySelectionWait.Wait p) :
      Placement α ha h₀ e
        (RecoveryComplementarySelectionWait.occurrence p α ha h₀ e (q.tick p))
        (q.wire p) (RecoveryComplementarySelectionWait.branch p α ha h₀ e q)
  | terminal (q : FactoryWireCoverage.TerminalWait p I) :
      Placement α ha h₀ e ((terminalPrefix p α ha h₀ e).at p (q.tick p))
        (q.wire p) (RecoveryComplementaryFactory.terminalWaitBranch p α ha h₀ e q)

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
  (e : Fin k ↪ I) {t : Occurrence p ((nativeSegments p α ha h₀ e).steps p)}
  {w : Wire p I} {A : Matrix (ZMod p) (ZMod p) ℂ → (I → ZMod p) → Matrix (TailOutput R I p) R ℂ}

theorem Placement.resolves (hz : Placement p α ha h₀ e t w A) (K : DitOp) :
    Resolves p α ha h₀ e K t w (A K) := by
  cases hz with
  | early q s h => exact .early q s h
  | allocation q s h => exact .allocation q s h
  | program q s h => exact .program q s h
  | selection q => exact .selection q
  | terminal q => exact .terminal q

variable [Nonempty I] (hpos : 1 ≤ k) (hk : k < Fintype.card I)

include hpos hk in
theorem placement_at (hw : IsWait p t w) : ∃ B, Placement (R := R) p α ha h₀ e t w B := by
  obtain ⟨_, hz, _⟩ := complete (R := R) p α ha h₀ e hpos hk t w hw 1
  cases hz with
  | early q s h => exact ⟨_, .early q s h⟩
  | allocation q s h => exact ⟨_, .allocation q s h⟩
  | program q s h => exact ⟨_, .program q s h⟩
  | selection q => exact ⟨_, .selection q⟩
  | terminal q => exact ⟨_, .terminal q⟩

include hpos hk in
theorem Placement.support (hz : Placement p α ha h₀ e t w A) (K : DitOp)
    (ψ : R → ℂ) (b : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (A K) ψ b) := by
  cases hz with
  | early q s h =>
    exact RecoveryComplementaryClock.wait_witness_support p α ha h₀ e hpos hk q s h K ψ b
  | allocation q s h =>
    exact RecoveryComplementaryHeldWait.allocation_support p α ha h₀ e hk s K ψ b
  | program q s h => exact RecoveryComplementaryProgramWait.support p α ha h₀ e hk s K ψ b
  | selection q => exact RecoveryComplementarySelectionWait.support p α ha h₀ e hk q K ψ b
  | terminal q =>
    cases q with
    | spectator s =>
      exact RecoveryComplementaryFactory.retained_wait_support p α ha h₀ e hk s K ψ b
    | unreadFlag s =>
      exact RecoveryComplementaryFactory.unreadFlag_wait_support p α ha h₀ e hk s K ψ b

end FTQCLean.AharonovBenOr.RecoveryComplementaryWaitCoverage

end

section

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

/-!
## Every active cut and every live wait in each complementary factory

An active tick carries the local branch type of its own gate. A wait
carries one local dit matrix and must be disjoint from the active gate
on a wire still live at that tick. A single cut is interpreted before
the selected word is extracted. All flag and junk records are retained.
-/

section

open PreparedFactory RecoveryFaultSets NativeSource FactoryInstrumentBoundary
open RecoveryComplementaryFactory (nativeSegments)
open RecoveryComplementaryActiveCoverage (Cut cut_at)
open FactoryWireClock (Occurrence IsWait)
open FactoryOutputRecovery (branchSlice)
open RecoveryComplementaryWaitCoverage (placement_at Placement)

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  (b : Bool)

abbrev FactorySteps := (nativeSegments p f.points f.inj f.nz (f.seeds b)).steps p

abbrev Active := Occurrence p (f.FactorySteps b)

abbrev Idle := {u : f.Active b × FactoryWireClock.Wire p I // IsWait p u.1 u.2}

/-- Active operations and in-lifetime waits before target rotation. -/
abbrev Internal := f.Active b ⊕ f.Idle b

open scoped _root_.Classical in
noncomputable instance idleFinite : Fintype (f.Idle b) := inferInstance

def asCut (i : f.Active b) : Cut p f.points f.inj f.nz (f.seeds b) :=
  (cut_at p f.points f.inj f.nz (f.seeds b) i).choose

theorem asCut_at (i : f.Active b) : (f.asCut b i).occurrence p = i :=
  (cut_at p f.points f.inj f.nz (f.seeds b) i).choose_spec

def Payload : f.Internal b → Type
  | .inl i => (f.asCut b i).Replacement p
  | .inr _ => Matrix (ZMod p) (ZMod p) ℂ

variable [Nonempty I] (hp : 0 < f.degree)

local notation "W" => (I → ZMod p)
local notation "Lab" => TailOutput Unit I p
local notation "Branches" => W → Matrix Lab Unit ℂ

def idleRun (i : f.Idle b) : Matrix (ZMod p) (ZMod p) ℂ → Branches :=
  (placement_at (R := Unit) p f.points f.inj f.nz (f.seeds b)
    (f.sourceDegree_pos hp b) (f.sourceDegree_lt b) i.property).choose

theorem idleRun_placement (i : f.Idle b) :
    Placement p f.points f.inj f.nz (f.seeds b) i.val.1 i.val.2 (f.idleRun b hp i) :=
  (placement_at (R := Unit) p f.points f.inj f.nz (f.seeds b)
    (f.sourceDegree_pos hp b) (f.sourceDegree_lt b) i.property).choose_spec

theorem idleRun_resolves (i : f.Idle b) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    RecoveryComplementaryWaitCoverage.Resolves p f.points f.inj f.nz (f.seeds b) K
      i.val.1 i.val.2 (f.idleRun b hp i K) :=
  (f.idleRun_placement b hp i).resolves p f.points f.inj f.nz (f.seeds b) K

def markedRun : (i : f.Internal b) → f.Payload b i → Branches
  | .inl i, K => Cut.branch p f.points f.inj f.nz (f.seeds b) (f.sourceDegree_pos hp b)
    (f.asCut b i) K
  | .inr i, K => f.idleRun b hp i K

abbrev Records (I : Type) [Fintype I] (p : ℕ) [Fact p.Prime] :=
  (I → ZMod p) × Junk I p

def slice (i : f.Internal b) (K : f.Payload b i) (r : Records I p) : W → ℂ :=
  branchSlice p (f.markedRun b hp i K) (Pi.single () 1) (sliceRecord p r.1 () r.2)

theorem slice_support (i : f.Internal b) (K : f.Payload b i) (r : Records I p) :
    SelectedSupport p (f.precursor b) (f.slice b hp i K r) := by
  cases i with
  | inl i =>
    exact Cut.support p f.points f.inj f.nz (f.seeds b) (f.sourceDegree_pos hp b)
      (f.sourceDegree_lt b) (f.asCut b i) K (Pi.single () 1) (sliceRecord p r.1 () r.2)
  | inr i =>
    exact (f.idleRun_placement b hp i).support p f.points f.inj f.nz (f.seeds b)
      (f.sourceDegree_pos hp b) (f.sourceDegree_lt b) K (Pi.single () 1)
      (sliceRecord p r.1 () r.2)

end

end

/-!
## Measured accuracy with a fully addressed complementary clock

For the additional active and wait cuts the remaining normalization
obligation is isolated at one fresh source. It is the unnormalized
sum of squared amplitudes over all flags, hidden workspace and
environment outcomes. No assertion concerning the data, the code,
the flag values or a correct readout appears in this condition.
-/

section

open PreparedFactory NativeSource RecoveryFaultSets FactoryInstrumentBoundary

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)
  (b : Bool) [Nonempty I] (hp : 0 < f.degree)

local instance recordPre : Fintype (PreBank I p) := inferInstance
local instance recordProbe : Fintype (PairedReplacement.Probe I p) := inferInstance
local instance recordBank : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance recordJunk : Fintype (Junk I p) := inferInstance
local instance recordFinite : Fintype (Records I p) := inferInstance

/-- A local list of faulty branches at *one* specified source
occurrence. Completeness refers to this fresh preparation alone. -/
structure FreshProgram {L W R : Type} [Fintype W] [Fintype R] (k : L → R → W → ℂ) where
  Label : Type
  [finite : Fintype Label]
  ops : Label → L
  mass : ∑ l : Label × R, ∑ x, star (k (ops l.1) l.2 x) * k (ops l.1) l.2 x = 1

attribute [instance] FreshProgram.finite

def FreshProgram.toSource {L R : Type} [Fintype R] (k : L → R → (I → ZMod p) → ℂ)
    (d : FreshProgram k) : Source I p where
  Label := d.Label × R
  ket l := k (d.ops l.1) l.2
  gram := d.mass

abbrev CutChannel (i : f.Internal b) := FreshProgram (f.slice b hp i)

def dispatch (i : f.Internal b) (d : f.CutChannel b hp i) : Source I p :=
  FreshProgram.toSource (f.slice b hp i) d

/-- In addition to all internal clocked events, each one-dit
transformation of the delivered target has its own address. -/
abbrev FullPort := f.Internal b ⊕ I

structure Components {J : Type} (channel : J → Type 1) (I : Type) [Fintype I] [DecidableEq I]
    (p : ℕ) [Fact p.Prime] where
  cuts : ∀ i, channel i
  rotation : I → KrausFamily (ZMod p) (ZMod p)
  complete : ∀ i, (rotation i).IsTP
  damaged : Finset (J ⊕ I) → Source I p

abbrev EveryPort := Components (f.CutChannel b hp) I p

theorem dispatch_support (i : f.Internal b) (d : f.CutChannel b hp i) :
    ∀ a, SelectedSupport p (f.precursor b) ((f.dispatch b hp i d).ket a) :=
  fun l => f.slice_support b hp i (d.ops l.1) l.2

def table (d : f.EveryPort b hp) : SourceTable (f.targetCode b) (f.FullPort b) where
  clean := rotate f.weights (f.start b)
  single := Sum.elim (fun i => rotate f.weights (f.dispatch b hp i (d.cuts i)))
    (fun i => badRotation f.weights (f.start b) i (d.rotation i) (d.complete i))
  multiple := d.damaged
  ideal := f.started b
  support := by
    rintro (i | i)
    · exact f.source_local b _ (f.dispatch_support b hp i (d.cuts i))
    · exact rotation_support f.weights (f.start b) i (d.rotation i) (d.complete i) (f.started b)

variable {w : Waits I p} {A : Type} [DecidableEq A] {R : Type} {t : ℕ}

abbrev CompleteClock (w : Waits I p) := f.SuppliedClock w f.FullPort

abbrev CompleteLedger (w : Waits I p) (t : ℕ) := f.SuppliedLedger w f.FullPort t

structure Equipment (w : Waits I p) where
  bank : Bool → (z : Bool) → I → f.EveryPort z hp
  reserves : Bool → Bool → Source I p
  rest : f.Devices w

def completeWorkshop (d : f.Equipment hp w) : f.Workshop w f.FullPort where
  sources j z i := f.table z hp (d.bank j z i)
  reserves := d.reserves
  rest := d.rest

variable (c : Fin t → f.CompleteClock w ↪ A) (s : ReadClock I p A)

structure CompleteRun (F : Finset A) where
  equipment : Fin t → f.Equipment hp w
  read : ReadDevices s F

def compileFull {F : Finset A} (d : f.CompleteRun hp s (t := t) (w := w) F) :
    f.TestRun c s F :=
  ⟨f.program c F (fun i => f.completeWorkshop hp (d.equipment i)), d.read⟩

variable {Ω : Type} [Fintype A] [Fintype Ω] [Fintype R] {n : ℕ}

local notation "Q" => (ZMod p × ZMod p)

/-- The only extra hypothesis in each fully clocked source is its
explicit local mass identity. The physical channels, the copy and
predicate labels, and their measurements are summed without selection. -/
theorem full_clock_accuracy (i : Fin n ≃ R × Q) (law : FaultRecordLaw A Ω)
    (η : ℝ) (hr : ∀ a, law.rates a ≤ η)
    (d : ∀ x : Finset A × Ω, f.CompleteRun hp s (t := t) (w := w) x.1)
    (ψ : R × Q → ℂ) (hψ : (∑ r, ∑ q, ψ (r, q) * star (ψ (r, q))) = 1) :
    let actual (x : Finset A × Ω) :=
      readoutCQ i (f.outputBlocks s x.1 (d x).read c
        (f.compileFull hp c s (d x)).physical ψ)
    let ideal := readoutCQ i (fun q => idealOutput (fun r => (sumLabels^[t] ψ) (r, q)))
    traceNorm ((∑ x, (law.pairWeight x : ℂ) • actual x) - ideal) ≤ 2 * f.loss c s η :=
  f.supplied_accuracy c s i law η hr (fun x => f.compileFull hp c s (d x)) ψ hψ

end

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

namespace FTQCLean.AharonovBenOr.FactoryMass

/-!
## Lifting local completeness through the terminal factory readout

Separate a family of operations before the final flag measurement from
its recorded columns. The flag projection is never divided by its
probability. A complete prefix gives exactly the unit total required
by the single-source program, including branches with invalid flags.
-/

section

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

local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype Work := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance : Fintype JunkI := inferInstance

variable {J : Type} [Fintype J]

def Normal (A : J → Branches) : Prop :=
  ∃ K : J → Matrix Work Unit ℂ, (KrausFamily.mk J K).IsTP ∧
    ∀ j f, FinalFactoryFault.projectReport (R := TRef) p f * K j = A j f

theorem Normal.of_prefix (K : KrausFamily Unit Work) (hK : K.IsTP)
    (A : K.Index → Branches)
    (h : ∀ j f, FinalFactoryFault.projectReport (R := TRef) p f * K.op j = A j f) :
    Normal p A := ⟨K.op, hK, h⟩

theorem Normal.mass {A : J → Branches} (h : Normal p A) :
    let k (j : J × (W × JunkI)) :=
      branchSlice p (A j.1) (Pi.single () 1) (sliceRecord p j.2.1 () j.2.2)
    ∑ j, ∑ x, star (k j x) * k j x = 1 := by
  obtain ⟨K, hK, h⟩ := h
  let L : KrausFamily Unit Work := ⟨J, K⟩
  let T := terminal p L
  have he := congrArg (fun M : Matrix Unit Unit ℂ => M () ())
    (show ∑ i, (T.op i)ᴴ * T.op i = 1 from terminal_isTP p L hK)
  let e : (J × W × JunkI) ≃ T.Index :=
    ⟨fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩, fun z => (z.1.1, z.1.2, z.2),
      fun _ => rfl, fun _ => rfl⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fintype.sum_unique, Matrix.one_apply_eq] at he
  dsimp only
  conv_rhs => rw [← he, ← Equiv.sum_comp e]
  refine sum_congr rfl fun ⟨j, f, u⟩ _ => sum_congr rfl fun x _ => ?_
  have hx : T.op (e (j, f, u)) (x, ()) () = branchSlice p (A j) (Pi.single () 1)
      (sliceRecord p f () u) x := by
    change (terminal p L).op ⟨⟨j, f⟩, u⟩ (x, ()) () = _
    rw [terminal_entry, branchSlice, Matrix.mulVec_single_one]
    rw [show L.op j = K j from rfl, h]
    rfl
  rw [hx]

def MatrixTP {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (M : J → Matrix Y X ℂ) : Prop := (KrausFamily.mk J M).IsTP

def KetTP (a : J → D → ℂ) : Prop :=
  MatrixTP (fun j => (Matrix.of fun x (_ : PUnit) => a j x))

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

theorem birth_normal (l : Initializer p e) (a : J → D → ℂ) (h : KetTP p a) :
    Normal p (fun j => FactoryInitializerInstrument.nativeBranch p α ha h₀ e l (a j)) := by
  let K : KrausFamily PUnit D := ⟨J, fun j => Matrix.of fun x _ => a j x⟩
  exact Normal.of_prefix p
    (FactoryInitializerInstrument.initializerPrefix (R := Unit) p α ha h₀ e l K)
    (FactoryInitializerInstrument.prefix_isTP p α ha h₀ e l h) _
    (FactoryInitializerInstrument.prefix_branch p α ha h₀ e l K)

theorem terminal_normal (t : FactoryTerminalClock.Tick I) (M : J → Matrix D D ℂ)
    (h : MatrixTP M) :
    Normal p (fun j => RecoveryComplementaryFactory.terminalBranch p α ha h₀ e t (M j)) := by
  let K : KrausFamily D D := ⟨J, M⟩
  exact Normal.of_prefix p (terminalFaultPrefix (R := Unit) p α ha h₀ e t K)
    (terminalFaultPrefix_isTP p α ha h₀ e t h) _
    (terminalFaultPrefix_eq p α ha h₀ e t K)

end

end

/-!
## Propagating a local completeness identity to a physical cut

The environment label stays the same when passing through clean
isometries, choosing a lane, or adjoining an untouched register.
-/

section

open FTQCLean.CircuitGram FTQCLean.RecordedKraus
open RepeatedExtraction (wordBasis addressedExtraction faultColumns)
open AddressedFaultSupport (eval eval_unitary)

noncomputable section

variable {J X Y Z : Type} [Fintype J] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z]

theorem MatrixTP.congr {M N : J → Matrix Y X ℂ} (h : MatrixTP M)
    (he : ∀ j, M j = N j) : MatrixTP N := funext he ▸ h

theorem MatrixTP.follow [DecidableEq Y] {M : J → Matrix Y X ℂ}
    (h : MatrixTP M) {U : Matrix Z Y ℂ} (hU : Uᴴ * U = 1) :
    MatrixTP (fun j => U * M j) := by
  change (followMatrix (KrausFamily.mk J M) U).IsTP
  rw [KrausFamily.isTP_iff_effect_eq_one, followMatrix_effect _ hU]
  exact KrausFamily.isTP_iff_effect_eq_one.mp h

theorem MatrixTP.start [DecidableEq Z] {M : J → Matrix Y X ℂ}
    (h : MatrixTP M) {V : Matrix X Z ℂ} (hV : Vᴴ * V = 1) :
    MatrixTP (fun j => M j * V) :=
  afterMatrix_isTP (K := KrausFamily.mk J M) h hV

theorem MatrixTP.put {M : J → Matrix X X ℂ} (h : MatrixTP M)
    {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    MatrixTP (fun j => ManyBody.placeAt (X := fun _ : I => X) i (M j)) :=
  placeFamily_isTP (addressedHom i) (addressedHom_star i) (K := KrausFamily.mk J M) h

private theorem lane_entry {I : Type} [Fintype I] [DecidableEq I] (i : I)
    (U : I → Matrix X X ℂ) (A : Matrix X X ℂ) :
    Matrix.piKronecker (fun l => if l = i then 1 else U l) *
      ManyBody.placeAt (X := fun _ : I => X) i A =
      Matrix.piKronecker (fun l => if l = i then A else U l) := by
  rw [ManyBody.placeAt_eq_piKronecker, Matrix.piKronecker_mul]
  congr 1
  funext l
  by_cases hl : l = i <;> simp [hl]

theorem MatrixTP.lane {M : J → Matrix X X ℂ} (h : MatrixTP M)
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (U : I → Matrix X X ℂ)
    (hU : ∀ l, U l ∈ Matrix.unitaryGroup X ℂ) :
    MatrixTP (fun j => Matrix.piKronecker (fun l => if l = i then M j else U l)) := by
  let V := fun l => if l = i then (1 : Matrix X X ℂ) else U l
  have hv : ∀ l, V l ∈ Matrix.unitaryGroup X ℂ := by
    intro l
    dsimp only [V]
    split
    · exact one_mem _
    exact hU l
  exact ((h.put i).follow (Matrix.mem_unitaryGroup_iff'.mp
    (Matrix.piKronecker_mem_unitaryGroup hv))).congr (fun j => lane_entry i U (M j))

theorem MatrixTP.raw (S : Type) [Fintype S] [DecidableEq S]
    {M : J → Matrix (X × Y) X ℂ} (h : MatrixTP M) :
    MatrixTP (fun j => Matrix.of fun (y : (S × X) × Y) (x : S × X) =>
      (1 : Matrix S S ℂ) y.1.1 x.1 * (M j) (y.1.2, y.2) x.2) :=
  reindexOutput_isTP (withLeftIdentity_isTP S (K := KrausFamily.mk J M) h)
    (Equiv.prodAssoc S X Y)

section Copy

variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  {p : ℕ} [Fact p.Prime]

local notation "Grid" => RepeatedExtraction.Basis I B p

theorem MatrixTP.copy {M : J → Matrix Grid Grid ℂ} (h : MatrixTP M)
    (before after : List (B × I)) :
    MatrixTP (fun j => faultColumns before after (M j)) := by
  have hl := h.follow (Matrix.mem_unitaryGroup_iff'.mp
    (eval_unitary (addressedExtraction (p := p) after)))
  have hr := hl.start (Matrix.mem_unitaryGroup_iff'.mp
    (eval_unitary (addressedExtraction (p := p) before)))
  have hi := hr.start (Matrix.basisInclusion_isIsometry (FactoryCopyInstrument.inputEmbedding p))
  let K := KrausFamily.mk J (fun j => eval (addressedExtraction after) *
    M j * eval (addressedExtraction before) *
    Matrix.basisInclusion (FactoryCopyInstrument.inputEmbedding p))
  have hk : (reindexOutput K (wordBasis (p := p)).symm).IsTP :=
    reindexOutput_isTP hi _
  refine MatrixTP.congr (M := fun j => (reindexOutput K (wordBasis (p := p)).symm).op j) hk ?_
  intro j
  ext y x
  change (eval (addressedExtraction after) * M j * eval (addressedExtraction before) *
    Matrix.basisInclusion (FactoryCopyInstrument.inputEmbedding p) :
      Matrix Grid (I → ZMod p) ℂ)
      ((wordBasis (p := p)).symm y) x = _
  rw [Matrix.mul_basisInclusion_apply]
  rfl

end Copy

end

end

end FTQCLean.AharonovBenOr.FactoryMass

/-!
## Lifting a cut through register layouts

Both orientations of the tensor product are needed in the four-word
head. The untouched tensor factors may themselves be isometries.
-/

section

open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactoryMass

open FTQCLean.CircuitGram FTQCLean.RecordedKraus

noncomputable section

variable {J X Y Z : Type} [Fintype J] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Z]

theorem MatrixTP.layout {X' Y' : Type} [Fintype X'] [DecidableEq X'] [Fintype Y']
    {M : J → Matrix Y X ℂ} (h : MatrixTP M) (e : X' ≃ X) (f : Y' ≃ Y) :
    MatrixTP (fun j => (M j).submatrix f e) :=
  KrausFamily.IsTP.reindex (K := KrausFamily.mk J M) h e f

theorem MatrixTP.right [DecidableEq Z] {M : J → Matrix Y X ℂ}
    (h : MatrixTP M) {U : Matrix Z Z ℂ} (hU : Uᴴ * U = 1) :
    MatrixTP (fun j => M j ⊗ₖ U) := by
  change ∑ j, (M j ⊗ₖ U)ᴴ * (M j ⊗ₖ U) = 1
  change ∑ j, (M j)ᴴ * M j = 1 at h
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU]
  refine Eq.trans ?_ (Matrix.one_kronecker_one (α := ℂ) (m := X) (n := Z))
  conv_rhs => rw [← h]
  ext ⟨x, i⟩ ⟨y, k⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul]

theorem MatrixTP.left [DecidableEq Z] {M : J → Matrix Y X ℂ}
    (h : MatrixTP M) {U : Matrix Z Z ℂ} (hU : Uᴴ * U = 1) :
    MatrixTP (fun j => U ⊗ₖ M j) := by
  change ∑ j, (U ⊗ₖ M j)ᴴ * (U ⊗ₖ M j) = 1
  change ∑ j, (M j)ᴴ * M j = 1 at h
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU]
  refine Eq.trans ?_ (Matrix.one_kronecker_one (α := ℂ) (m := Z) (n := X))
  conv_rhs => rw [← h]
  ext ⟨i, x⟩ ⟨k, y⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.mul_sum]

omit [Fintype Z] in
theorem MatrixTP.lift [Finite Z] [DecidableEq Z] {M : J → Matrix Y X ℂ}
    {X' Y' : Type} [Fintype X'] [DecidableEq X'] [Fintype Y']
    (h : MatrixTP M) (e : X' ≃ X × Z) (f : Y' ≃ Y × Z) :
    MatrixTP (fun j => FactoryProbes.lift (M j) e f) := by
  let _ := Fintype.ofFinite Z
  have ho : (1 : Matrix Z Z ℂ)ᴴ * 1 = 1 := by rw [Matrix.conjTranspose_one, Matrix.one_mul]
  exact (h.right ho).layout e f

theorem MatrixTP.update {M : J → Matrix X X ℂ} (h : MatrixTP M)
    {I : Type} [Fintype I] [DecidableEq I] (i : I) (U : I → Matrix X X ℂ)
    (hU : ∀ l, U l ∈ Matrix.unitaryGroup X ℂ) :
    MatrixTP (fun j => Matrix.piKronecker (Function.update U i (M j))) := by
  refine (h.lane i U hU).congr ?_
  intro j
  congr 1
  funext l
  by_cases hl : l = i <;> simp [hl]

theorem MatrixTP.region {I : Type} [Fintype I] [DecidableEq I] (S : Finset I)
    {M : J → Matrix (S → X) (S → X) ℂ} (h : MatrixTP M) :
    MatrixTP (fun j => ManyBody.place (X := fun _ : I => X) S (M j)) :=
  h.lift (ManyBody.cutEquiv (fun _ : I => X) S) (ManyBody.cutEquiv (fun _ : I => X) S)

theorem MatrixTP.ports {I : Type} [Fintype I] [DecidableEq I] (S : Finset I)
    {M : J → Matrix (S → X) (S → X) ℂ} (h : MatrixTP M) :
    MatrixTP (fun j => Matrix.placeOn (X := fun _ : I => X) S (M j)) :=
  h.lift (Register.cut (fun _ : I => X) S) (Register.cut (fun _ : I => X) S)

end

end FTQCLean.AharonovBenOr.FactoryMass

end

end

section

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FactoryMass

/-!
## Unread flags and retained physical wires

An idle on a hidden output register is still a channel on the live
joint space. Reorder it across the projective report only when the
wire cannot be a measured flag. For an unread flag use the explicit
cut at its future physical read.
-/

section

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

local instance terminalWaitMassInst1 : Fintype TRef := inferInstance
local instance terminalWaitMassInst2 : Fintype In := inferInstance
local instance terminalWaitMassInst3 : Fintype Bank := inferInstance
local instance terminalWaitMassInst4 : Fintype (PairedReplacement.LaneSite I p) := inferInstance

local instance terminalWaitMassInst5 : Fintype {s : PairedReplacement.LaneSite I p //
    s ≠ PrivateRejectionFlags.flagSite p} := inferInstance

local instance terminalWaitMassInst6 : Fintype (PairedReplacement.SpareBank I p) := inferInstance
local instance terminalWaitMassInst7 : Fintype Held := inferInstance
local instance terminalWaitMassInst8 : Fintype Work := inferInstance
local instance terminalWaitMassInst9 : DecidableEq TRef := inferInstance
local instance terminalWaitMassInst10 : DecidableEq In := inferInstance
local instance terminalWaitMassInst11 : DecidableEq Bank := inferInstance
local instance terminalWaitMassInst12 : DecidableEq Held := FinalFactoryFault.finalDecEqRest p
local instance terminalWaitMassInst13 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

open FactoryTerminalClock (portOp portFamily_isTP readPart_complete)
open RecoveryComplementaryFactory (cleanBeforeReadout terminalWaitBranch)
open FactoryClockedIdle (heldOutputOp)

theorem MatrixTP.untouchedLeft {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (S : Type) [Fintype S] [DecidableEq S] {M : J → Matrix Y X ℂ} (h : MatrixTP M) :
    MatrixTP (fun j => (1 : Matrix S S ℂ) ⊗ₖ M j) :=
  withLeftIdentity_isTP S (K := KrausFamily.mk J M) h

theorem MatrixTP.untouchedRight {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (S : Type) [Fintype S] [DecidableEq S] {M : J → Matrix Y X ℂ} (h : MatrixTP M) :
    MatrixTP (fun j => M j ⊗ₖ (1 : Matrix S S ℂ)) :=
  h.right (by rw [Matrix.conjTranspose_one, Matrix.one_mul])

theorem record_tp (s : FactoryInverseClock.RecordWire p I)
    (M : J → DitOp) (h : MatrixTP M) :
    MatrixTP (fun j => s.op (R := Unit) p (M j)) := by
  cases s with
  | fourth i => exact ((h.put i).untouchedLeft Unit).untouchedRight (PreBank I p)
  | preliminary i z =>
    exact ((h.put z).lane i (fun _ => 1) (fun _ => one_mem _)).untouchedLeft (Unit × W)

theorem held_tp (s : FactorySelectionLifetime.Wire p I)
    (M : J → DitOp) (h : MatrixTP M) :
    MatrixTP (fun j => s.op (R := Unit) p (M j)) := by
  cases s with
  | probe i =>
    exact ((h.put i).untouchedLeft TRef).untouchedRight (PairedReplacement.SpareBank I p)
  | workspace i z =>
    exact ((h.put z).lane i (fun _ => 1) (fun _ => one_mem _)).untouchedLeft (TRef × Probe)
  | earlyRecord z =>
    exact ((record_tp p z M h).untouchedRight Probe).untouchedRight
      (PairedReplacement.SpareBank I p)

theorem held_output_tp (M : J → Matrix Held Held ℂ) (h : MatrixTP M) :
    MatrixTP (fun j => heldOutputOp (R := Unit) p (M j)) :=
  h.lift ((FinalFactoryFault.registers p).trans (Equiv.prodComm _ _))
    ((FinalFactoryFault.registers p).trans (Equiv.prodComm _ _))

theorem terminal_port_tp (s : ElementarySwap.Site I) (M : J → DitOp) (h : MatrixTP M) :
    MatrixTP (fun j => portOp (R := Unit) p s (M j)) :=
  portFamily_isTP (R := Unit) p s (K := KrausFamily.mk J M) h

theorem wire_tp (s : FactoryTerminalClock.Wire p I)
    (M : J → DitOp) (h : MatrixTP M) :
    MatrixTP (fun j => s.op (R := Unit) p (M j)) := by
  cases s with
  | record z => exact held_output_tp p _ (held_tp p z M h)
  | selected i => exact terminal_port_tp p (i, some .data) M h
  | spare i => exact terminal_port_tp p (i, some .target) M h
  | scratch i => exact terminal_port_tp p (i, none) M h

theorem terminal_wait_normal (q : FactoryWireCoverage.TerminalWait p I)
    (M : J → DitOp) (h : MatrixTP M) :
    Normal p (fun j => terminalWaitBranch (R := Unit) p α ha h₀ e q (M j)) := by
  have ha' := cleanBeforeReadout_isometry (R := Unit) p α ha h₀ e
  cases q with
  | spectator z =>
    refine ⟨_, (wire_tp p z.wire M h).start ha', ?_⟩
    intro j f
    have hc := z.wire.commutes_readPart (R := Unit) p (M j)
      (ElementaryReplacement.coordinates I) f
    rw [readPart_complete] at hc
    simp only [terminalWaitBranch, FactoryTerminalClock.Slot.columns_terminal,
      ← Matrix.mul_assoc, hc.eq]
  | unreadFlag z =>
    refine ⟨_, (terminal_port_tp p (z.site, some .reject) M h).start ha', ?_⟩
    intro j f
    simp only [terminalWaitBranch, FactoryTerminalClock.UnreadFlagSlot.columns_terminal,
      Matrix.mul_assoc]

end

end

section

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
## Lifting the preliminary compiler and the complementary tail

A completed pre-bank matrix can be arbitrary on every row, including
the rejected rows. The tail merely reindexes, allocates fresh work
and runs the same reversible conditional replacement circuit.
-/

section

local instance preliminaryMassInst1 : Fintype TRef := inferInstance
local instance preliminaryMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance preliminaryMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance preliminaryMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance preliminaryMassInst5 : Fintype Work := inferInstance
local instance preliminaryMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance preliminaryMassInst7 : Fintype JunkI := inferInstance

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

local instance preliminaryMassInst8 : Fintype H := inferInstance
local instance preliminaryMassInst9 : Fintype Live := inferInstance
local instance preliminaryMassInst10 : Fintype Pre := inferInstance
local instance preliminaryMassInst11 : Fintype In := inferInstance
local instance preliminaryMassInst12 : DecidableEq W := inferInstance
local instance preliminaryMassInst13 : DecidableEq Spect := inferInstance
local instance preliminaryMassInst14 : DecidableEq Live := inferInstance
local instance preliminaryMassInst15 : DecidableEq H := inferInstance
local instance preliminaryMassInst16 : DecidableEq Pre := inferInstance
local instance preliminaryMassInst17 : DecidableEq TRef := inferInstance
local instance preliminaryMassInst18 : DecidableEq In := inferInstance

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

theorem Normal.congr {A B : J → Branches} (h : Normal p A)
    (he : ∀ j f, A j f = B j f) : Normal p B :=
  (show A = B from funext (fun j => funext (he j))) ▸ h

theorem tail_normal (C D' : Set W) (M : J → Matrix Pre Unit ℂ) (h : MatrixTP M) :
    Normal p (fun j f => elementaryTail p C D' f (M j)) := by
  let U : Matrix Work In ℂ := ElementaryReplacement.prepareAndReplace p TRef C D'
  have hu : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [ElementaryReplacement.prepareAndReplace_eq]
    exact @Matrix.basisInclusion_isIsometry Work In _
      (ElementaryReplacement.instDecidableEqWithWork p) _ _
  have ht : MatrixTP (fun j => (M j).submatrix (tailLayout p).symm id) :=
    reindexOutput_isTP (K := KrausFamily.mk J M) h (tailLayout p).symm
  refine ⟨_, ht.follow hu, ?_⟩
  intro j f
  simp only [elementaryTail, ElementaryReplacement.replacementBranch,
    FinalFactoryFault.projectReport, U, Matrix.mul_assoc]

theorem preliminaryCopy_tp (before after : List (I × I)) (M : J → Matrix Grid Grid ℂ)
    (h : MatrixTP M) :
    MatrixTP (fun j => beforeTailWithCopyFault (R := Unit) p α ha h₀ e before after (M j)) := by
  have hc : MatrixTP (fun j =>
      PrivateRejectionFlags.replacementColumns p Live before after (M j)) :=
    (h.copy before after).raw Live
  have hp := (hc.start (nativeHead_isometry p α ha h₀ e)).follow
    (bankProgram_isometry p (zeroLabelCode α h₀ k))
  refine (hp.follow (control_isometry p α ha h₀)).congr ?_
  intro j
  simp only [FactoryPreliminaryInstrument.control, bankProgram,
    beforeTailWithCopyFault, PrivateRejectionFlags.prepareCopyReplacement, Matrix.mul_assoc]

theorem preliminaryBank_tp (i : I)
    (loc : J → PredicateLocation p (zeroLabelCode α h₀ k : Set W))
    (h : MatrixTP (fun j => predicateLocationMatrix p (loc j).before (loc j).after
      (loc j).replacement)) :
    MatrixTP (fun j => predicateLocationBeforeTail (R := Unit) p α ha h₀ e i (loc j)) := by
  let C : Set W := zeroLabelCode α h₀ k
  let B := fun j => onePredicateLane p C i
    (predicateLocationMatrix p (loc j).before (loc j).after (loc j).replacement)
  have hb : MatrixTP B := h.lane i (fun _ =>
    eval ((PrivateRejectionFlags.laneSchedule p C).map FeedbackGate.addressed))
      (fun _ => eval_unitary _)
  have ht : MatrixTP (fun j => (1 : Matrix H H ℂ) ⊗ₖ B j) :=
    withLeftIdentity_isTP H (K := KrausFamily.mk J B) hb
  have hp := ht.start (beforeWorkspace_isometry p α ha h₀ e)
  refine (hp.follow (control_isometry p α ha h₀)).congr ?_
  intro j
  simp only [FactoryPreliminaryInstrument.control, beforeWorkspace,
    predicateLocationBeforeTail, prepareWithPredicateLane, B, C, Matrix.mul_assoc]

end

/-!
## Normalization at every physical gate of the four-word head

The two SUMs and the two weighted Fourier gates have different local
dimensions. The proof lifts the replacement on its actual input basis,
keeps all uncharged gates, then restores the original coordinate order.
-/

section

local instance headMassInst1 : Fintype TRef := inferInstance
local instance headMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance headMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance headMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance headMassInst5 : Fintype Work := inferInstance
local instance headMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance headMassInst7 : Fintype JunkI := inferInstance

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

local instance headMassInst8 : Fintype H := inferInstance
local instance headMassInst9 : Fintype Live := inferInstance
local instance headMassInst10 : Fintype Pre := inferInstance
local instance headMassInst11 : Fintype In := inferInstance
local instance headMassInst12 : DecidableEq W := inferInstance
local instance headMassInst13 : DecidableEq Spect := inferInstance
local instance headMassInst14 : DecidableEq Live := inferInstance
local instance headMassInst15 : DecidableEq H := inferInstance
local instance headMassInst16 : DecidableEq Pre := inferInstance
local instance headMassInst17 : DecidableEq TRef := inferInstance
local instance headMassInst18 : DecidableEq In := inferInstance

variable (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)

open RecoveryFaultLocations (FourierDirection)
open PreparedFactory.Schedule (HeadGate)
open FactoryGateIndex (HeadInput headFault)

local notation "Pair" => D × D
local notation "Cell" => Pair × Pair

def ForwardTP (g : HeadGate) (M : J → Matrix (HeadInput p g) (HeadInput p g) ℂ) : Prop :=
  match g, M with
  | .sum12, M | .sum34, M => MatrixTP (X := Pair) (Y := Pair) M
  | .firstFourier, M | .thirdFourier, M => MatrixTP (X := D) (Y := D) M

private theorem ident_iso (X : Type) [Fintype X] [DecidableEq X] :
    (1 : Matrix X X ℂ)ᴴ * 1 = 1 := by rw [Matrix.conjTranspose_one, Matrix.one_mul]

theorem forward_cell (g : HeadGate) (M : J → Matrix (HeadInput p g) (HeadInput p g) ℂ)
    (h : ForwardTP p g M) (c : Dˣ) :
    MatrixTP (fun j => (headFault p g (M j)).cell p c) := by
  let U := weightedFourier p c ⊗ₖ (1 : Matrix D D ℂ)
  have hU : Uᴴ * U = 1 :=
    isometry_tensor (Matrix.mem_unitaryGroup_iff'.mp (weightedFourier_unitary p c)) (ident_iso D)
  have h₁ : (sum12Cell p)ᴴ * sum12Cell p = 1 :=
    isometry_tensor (Matrix.mem_unitaryGroup_iff'.mp (ditSUM_unitary p)) (ident_iso Pair)
  have h₂ : (sum34Cell p)ᴴ * sum34Cell p = 1 :=
    isometry_tensor (ident_iso Pair) (Matrix.mem_unitaryGroup_iff'.mp (ditSUM_unitary p))
  have hr : (rotateCell p c)ᴴ * rotateCell p c = 1 := isometry_tensor hU hU
  cases g with
  | sum12 =>
    have hm : MatrixTP (X := Pair) (Y := Pair) M := h
    exact ((hm.right (ident_iso Pair)).follow h₂).follow hr
  | sum34 =>
    have hm : MatrixTP (X := Pair) (Y := Pair) M := h
    exact ((hm.left (ident_iso Pair)).start h₁).follow hr
  | firstFourier =>
    have hm : MatrixTP (X := D) (Y := D) M := h
    exact ((hm.right (ident_iso D)).right hU).start (isometry_mul h₂ h₁)
  | thirdFourier =>
    have hm : MatrixTP (X := D) (Y := D) M := h
    exact ((hm.right (ident_iso D)).left hU).start (isometry_mul h₂ h₁)

private theorem cell_unitary (c : Dˣ) :
    idealHeadCell p c ∈ Matrix.unitaryGroup Cell ℂ := by
  have h₁ := Matrix.kronecker_mem_unitary (ditSUM_unitary p)
    (one_mem (Matrix.unitaryGroup Pair ℂ))
  have h₂ := Matrix.kronecker_mem_unitary (one_mem (Matrix.unitaryGroup Pair ℂ))
    (ditSUM_unitary p)
  have hU := Matrix.kronecker_mem_unitary (weightedFourier_unitary p c)
    (one_mem (Matrix.unitaryGroup D ℂ))
  exact mul_mem (Matrix.kronecker_mem_unitary hU hU) (mul_mem h₂ h₁)

theorem forward_head_tp (i : I) (g : HeadGate)
    (M : J → Matrix (HeadInput p g) (HeadInput p g) ℂ) (h : ForwardTP p g M) :
    MatrixTP (fun j => nativeHeadWithFault p Unit α ha h₀ e i (headFault p g (M j))) := by
  let w := polynomialFourierWeights p α ha h₀
  have hv := (forward_cell p g M h (w i)).update i (fun l => idealHeadCell p (w l))
    (fun l => cell_unitary p (w l))
  have hh := hv.lift (headByCoordinate (R := Unit) p) (headByCoordinate (R := Unit) p)
  refine (hh.start (attachHead_zero_isometry p α ha h₀ e)).congr ?_
  intro j
  exact (nativeHeadWithFault_coordinate (R := Unit) p α ha h₀ e i _).symm

theorem prepare_control_iso (C : Set W) (x : W) :
    (PrivateRejectionFlags.prepareAndControl p Spect C x)ᴴ *
      PrivateRejectionFlags.prepareAndControl p Spect C x = 1 := by
  rw [PrivateRejectionFlags.prepareAndControl_eq]
  exact Matrix.basisInclusion_isIsometry _

set_option maxHeartbeats 600000 in
-- The head and prepared bank carry different nested instances for the same wire layout.
theorem forward_tp (i : I) (g : HeadGate)
    (M : J → Matrix (HeadInput p g) (HeadInput p g) ℂ) (h : ForwardTP p g M) :
    MatrixTP (fun j => beforeTailWithHeadFault (R := Unit) p α ha h₀ e i
      (headFault p g (M j))) := by
  have ht := (forward_head_tp p α ha h₀ e i g M h).follow
    (prepare_control_iso p (zeroLabelCode α h₀ k) 1)
  refine (ht.follow (undoFirst_isometry p
    (polynomialFourierWeights p α ha h₀))).congr ?_
  intro j
  rfl

set_option maxHeartbeats 600000 in
-- Unfolding the inverse rotation exposes the complete five-word spectator layout.
theorem inverse_tp (i : I) (M : J → Matrix D D ℂ) (h : MatrixTP M) :
    MatrixTP (fun j => inverseGateBeforeTail (R := Unit) p α ha h₀ e i (M j)) := by
  let w := polynomialFourierWeights p α ha h₀
  let d := FourierDirection.inverse
  have hp := h.update i (fun l => d.factor (w l)) (fun l => d.factor_unitary _)
  have ht := hp.lift (focusFirst (R := Unit) p) (focusFirst (R := Unit) p)
  refine (ht.start (isometry_mul (prepare_control_iso p (zeroLabelCode α h₀ k) 1)
    (nativeHead_isometry p α ha h₀ e))).congr ?_
  intro j
  rfl

end

end

end

end FTQCLean.AharonovBenOr.FactoryMass

end

/-!
## Recompilation preserves the normalization of every early birth

The indexed active schedule represents a nonseed initializer at its
first touched port. Translate that exact choice to the physical
preparation vector, then use the single-dit Gram identity.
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

local instance earlyBirthMassInst1 : Fintype TRef := inferInstance
local instance earlyBirthMassInst2 : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance earlyBirthMassInst3 : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance earlyBirthMassInst4 : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance earlyBirthMassInst5 : Fintype Work := inferInstance
local instance earlyBirthMassInst6 : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance earlyBirthMassInst7 : Fintype JunkI := inferInstance

variable {J : Type} [Fintype J]

open RecoveryComplementaryClock (earlyLabel corrected)
open RecoveryComplementaryEarly (Fault ofOriginal ofOriginal_recompile)
open FactoryWireClock (phase)
open FactoryInitializerInstrument (nativeBranch)

variable [Nonempty I] (α : I → ZMod p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
  (e : Fin k ↪ I)

theorem recompile_normal (v : J → LocatedFault p α ha h₀ e)
    (g : J → Fault p α ha h₀ e)
    (he : ∀ j, ofOriginal p α ha h₀ e (v j) = some (g j))
    (h : MatrixTP (fun j => Fault.columns (R := Unit) p α ha h₀ e (g j))) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀ ((v j).branch p)) := by
  refine Normal.congr p (tail_normal p (zeroLabelCode α h₀ k)
    (reedSolomon α (Fintype.card I - k)) _ h) ?_
  exact fun j f => (ofOriginal_recompile p α ha h₀ e (v j) (g j) (he j) f).symm

theorem birth_match (hp : 1 ≤ k) (l : Initializer p e)
    (hl : earlyLabel p (l.step p) = true) (a : D → ℂ) (f : W) :
    nativeBranch (R := Unit) p α ha h₀ e l a f =
      corrected (k := k) p α h₀ ((l.location p α ha h₀ e hp a).branch p) f := by
  cases l with
  | seed b i =>
    rw [nativeBranch, RecoveryComplementaryEarly.resourceInitializerBranch,
      seedInitialization_eq]
    let M := weightedFourier p 1 * Matrix.of (fun y z : D => if z = 0 then a y else 0)
    exact (ofOriginal_recompile (R := Unit) p α ha h₀ e
      ((Initializer.seed b i).location p α ha h₀ e hp a)
      (.preparation b (.seed i) M) (by cases b <;> rfl) f).symm
  | nonseed b i hi =>
    let w := FactoryInitialization.nonseed_location p α ha h₀ e hp i hi a
    have he := w.choose_spec.choose_spec
    rw [nativeBranch, RecoveryComplementaryEarly.resourceInitializerBranch, he]
    exact (ofOriginal_recompile (R := Unit) p α ha h₀ e
      ((Initializer.nonseed b i hi).location p α ha h₀ e hp a)
      (.preparation b w.choose w.choose_spec.choose) (by cases b <;> rfl) f).symm
  | preliminaryCopy i j =>
    exact (ofOriginal_recompile (R := Unit) p α ha h₀ e
      ((Initializer.preliminaryCopy i j).location p α ha h₀ e hp a)
      (FactoryPreliminaryInstrument.Location.fault p α ha h₀ e (.copy i j) a) rfl f).symm
  | preliminaryWorkspace i j =>
    exact (ofOriginal_recompile (R := Unit) p α ha h₀ e
      ((Initializer.preliminaryWorkspace i j).location p α ha h₀ e hp a)
      (FactoryPreliminaryInstrument.Location.fault p α ha h₀ e (.workspace i j) a) rfl f).symm
  | finalCopy i j | finalWorkspace i j => simp [earlyLabel, Initializer.step, phase] at hl
  | scratch i => simp [earlyLabel, Initializer.step, phase] at hl

theorem early_birth (hp : 1 ≤ k) (l : Initializer p e) (hl : earlyLabel p (l.step p) = true)
    (M : J → D → ℂ) (h : KetTP p M) :
    Normal p (fun j => corrected (R := Unit) (k := k) p α h₀
      ((l.location p α ha h₀ e hp (M j)).branch p)) :=
  Normal.congr p (birth_normal p α ha h₀ e l M h)
    (fun j => birth_match p α ha h₀ e hp l hl (M j))

omit [Nonempty I] in
theorem late_birth (l : RecoveryComplementaryBirth.Location I p)
    (M : J → D → ℂ) (h : KetTP p M) :
    Normal p (fun j => FactoryInitializerInstrument.finalBranch (R := Unit)
      p α ha h₀ e l (M j)) := by
  cases l with
  | finalCopy i j => exact birth_normal p α ha h₀ e (.finalCopy i j) M h
  | finalWorkspace i s => exact birth_normal p α ha h₀ e (.finalWorkspace i s) M h
  | scratch i => exact birth_normal p α ha h₀ e (.scratch i) M h

end

end FTQCLean.AharonovBenOr.FactoryMass

end
