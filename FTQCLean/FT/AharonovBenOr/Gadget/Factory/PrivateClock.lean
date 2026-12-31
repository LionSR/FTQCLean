/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.AddressedLaneClock
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.IdleFaults
import FTQCLean.Circuit.BankAllocationClock

/-!
# The clock of the private copy banks

Waits while the copy banks are allocated and while the preliminary predicates are computed.
-/

open Matrix

/-! ## The addressed lane clock for the private arithmetic compiler -/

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

/-!
## Serial clock of the paired predicate bank

Instantiate the shared allocated-lane clock on the actual paired
predicate arithmetic. A bank-wire idle may occur while another lane
is active. The entire dirty bank remains in the recorded branch.
-/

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

section

open scoped Kronecker

/-!
## Preliminary copy and predicate idle faults

The raw copy bank is present at the start of copying. The additional
arithmetic workspace is attached only after copying. Each declared
idle is compared at the output of that allocation and compiler
sequence, on arbitrary joint head inputs. The result can be composed
with the real coupling, inverse rotation and paired replacement.

Preliminary flags remain coherent controls and recorded outputs. The
paired flags are read at the original final boundary.
-/

namespace FTQCLean.AharonovBenOr.FactoryPreliminaryChronology

open PreparedFactory
open ElementaryReplacement (coordinates)
open PrivateRejectionFlags (Raw LiveData laneSchedule predicateBank)

variable {I R : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p

/-- The preliminary bank uses the same serial lane clock as the paired
bank, instantiated on the literal single-word arithmetic list. -/
abbrev ArithmeticSlot (C : Set W) := FactoryLaneClock.Slot (I := I) p (laneSchedule p C)

theorem compiler_schedule_labels (C : Set W) :
    (FactoryLaneClock.schedule p (laneSchedule p C)).map
        (fun x => Schedule.Step.prePredicate x.1 x.2) =
      (coordinates I).flatMap
        (fun j => (laneSchedule p C).map (Schedule.Step.prePredicate j)) :=
  FactoryLaneClock.schedule_labels p (laneSchedule p C) Schedule.Step.prePredicate

theorem compiler_idle_resolve (C : Set W) (z : ArithmeticSlot p C)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : PredicateLocation p C,
      z.run p (laneSchedule p C) K = onePredicateLane p C z.lane
        (predicateLocationMatrix p r.before r.after r.replacement) := by
  obtain ⟨r, hr⟩ := FactoryLaneClock.Slot.resolve p (laneSchedule p C) z K
    (FeedbackCircuit.tableSchedule_touches (PrivateRejectionFlags.predicateOffset p C) z.wire)
  exact ⟨⟨r.before, r.gate, r.after, r.cut, r.op, r.supported⟩, hr⟩

/-- Only the raw copy wires are present in the first variant. In the
second variant the compiler workspace is already attached. -/
inductive Idle (C : Set W)
  | copy (slot : FactoryClockedIdle.PreliminarySlot p I)
  | compiler (slot : ArithmeticSlot p C)

variable [DecidableEq R]

local notation "Held" => LiveData (Spectators R I p) I p
local notation "Copied" => Head R I p × Raw I p

local instance : DecidableEq (Spectators R I p) := inferInstance
local instance : DecidableEq Held := inferInstance
local instance : DecidableEq (Head R I p) := inferInstance
local instance : DecidableEq (PreBank I p) := inferInstance
local instance : DecidableEq (WithPreBank R I p) := inferInstance
local instance : DecidableEq Copied := inferInstance

/-- Actual raw-copy columns for one declared idle, lifted over the
other head registers and the reference. -/
noncomputable def copyWithIdle (z : FactoryClockedIdle.PreliminarySlot p I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) : Matrix Copied (Head R I p) ℂ :=
  let E := ManyBody.placeAt (X := fun _ : RepeatedExtraction.Site I I => ZMod p) z.wire K
  Matrix.of fun y x => (1 : Matrix Held Held ℂ) y.1.1 x.1 *
    FactoryClockedIdle.copyIdleColumns p z E (y.1.2, y.2) x.2

private theorem copyWithIdle_one (z : FactoryClockedIdle.PreliminarySlot p I) :
    copyWithIdle (R := R) p z 1 = PrivateRejectionFlags.copyColumns p Held := by
  ext y x
  rw [copyWithIdle, Matrix.of_apply, ManyBody.placeAt_one,
    FactoryClockedIdle.copyIdleColumns, Matrix.of_apply, AddressedIdle.Slot.run_one,
    PrivateRejectionFlags.copyColumns, Matrix.kronecker_apply, FactoryClockedIdle.copy_address]

variable [Fintype R]

local instance : Fintype (Spectators R I p) := inferInstance
local instance : Fintype Held := inferInstance
local instance : Fintype (Head R I p) := inferInstance
local instance : Fintype Copied := inferInstance
local instance : Fintype (PreBank I p) := inferInstance
local instance : Fintype (WithPreBank R I p) := inferInstance

/-- Attach the existing compiler workspace to the actual copied words,
then run the specified bank program. This is a rectangular operator. -/
noncomputable def compileAfterCopy (B : Matrix (PreBank I p) (PreBank I p) ℂ) :
    Matrix (WithPreBank R I p) Copied ℂ :=
  ((1 : Matrix (Head R I p) (Head R I p) ℂ) ⊗ₖ B) *
    Matrix.basisInclusion (PrivateRejectionFlags.allocateBank p)

/-- The full preliminary-stage matrix with a single idle replaced.
The later component never receives a newly blank raw word. -/
noncomputable def Idle.columns (C : Set W) (z : Idle p C)
    (K : Matrix (ZMod p) (ZMod p) ℂ) : Matrix (WithPreBank R I p) (Head R I p) ℂ :=
  match z with
  | .copy s => compileAfterCopy p (predicateBank p C) * copyWithIdle p s K
  | .compiler s => compileAfterCopy p (s.run p (laneSchedule p C) K) *
      PrivateRejectionFlags.copyColumns p Held

theorem Idle.columns_one (C : Set W) (z : Idle p C) :
    z.columns (R := R) p C 1 = PrivateRejectionFlags.prepare p Held C := by
  cases z with
  | copy s =>
    dsimp only [Idle.columns]
    rw [copyWithIdle_one]
    rfl
  | compiler s =>
    dsimp only [Idle.columns]
    rw [s.run_one p (laneSchedule p C)]
    rfl

/-- A resolved preliminary idle names one of the two existing native
gate operations. Its type records the lane and the real gate cut. -/
inductive Replacement (C : Set W)
  | copy (cut : PreliminaryCopyCut (I := I) p)
  | compiler (lane : I) (cut : PredicateLocation p C)

/-- The matrix at the common preliminary output boundary, for arbitrary
joint input amplitudes. This allows composition with any later circuit. -/
noncomputable def Replacement.columns (C : Set W) (r : Replacement p C) :
    Matrix (WithPreBank R I p) (Head R I p) ℂ :=
  match r with
  | .copy c => PrivateRejectionFlags.prepareCopyReplacement p Held C
      c.before c.after c.replacement
  | .compiler lane c => prepareWithPredicateLane p C lane
      (predicateLocationMatrix p c.before c.after c.replacement)

/-- The exact physical matrix resolves before any use of the preliminary
flags. The two alternatives share an allocated compiler output basis. -/
theorem Idle.resolve_columns (C : Set W) (z : Idle p C)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : Replacement p C, z.columns (R := R) p C K = r.columns p C := by
  cases z with
  | copy s =>
    obtain ⟨c, hc⟩ := FactoryClockedIdle.preliminaryCopy_withReference (R := Held) p s K
    refine ⟨.copy c, ?_⟩
    have h : copyWithIdle (R := R) p s K =
        PrivateRejectionFlags.replacementColumns p Held c.before c.after c.replacement := by
      ext y x
      exact hc y x
    dsimp only [Idle.columns, Replacement.columns]
    rw [h]
    rfl
  | compiler s =>
    obtain ⟨c, hc⟩ := compiler_idle_resolve p C s K
    refine ⟨.compiler s.lane c, ?_⟩
    dsimp only [Idle.columns, Replacement.columns]
    rw [hc]
    rfl

/-- The physical suffix sees the actual preliminary compiler output.
The final report is from the paired predicate and the preliminary
report word remains on its original bank. -/
noncomputable def finish (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (B : Matrix (WithPreBank R I p) (Head R I p) ℂ) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  afterTail p α h₀ d f (undoFirst p (polynomialFourierWeights p α ha h₀) *
    (PrivateRejectionFlags.nativeControl p (Spectators R I p) 1 *
      (B * nativeHead p R α ha h₀ e 0)))

noncomputable def Idle.factoryBranch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (z : Idle p (zeroLabelCode α h₀ d : Set W))
    (K : Matrix (ZMod p) (ZMod p) ℂ) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  finish p α ha h₀ e (z.columns p (zeroLabelCode α h₀ d) K) f

theorem Idle.factoryBranch_one (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (z : Idle p (zeroLabelCode α h₀ d : Set W)) (f : W) :
    z.factoryBranch p α ha h₀ e 1 f = nativeFactoryBranch p R α ha h₀ e 0 f := by
  rw [Idle.factoryBranch, Idle.columns_one, finish, nativeFactoryBranch,
    nativeBeforeTail, beforeTail, PrivateRejectionFlags.prepareAndControl]
  dsimp only
  rw [Matrix.mul_assoc]
  rfl

/-- The exact same original factory gate accounts for the idle in all
final report branches. The preliminary flag word stays in the output
bank, with no projection or reset inserted before the coupling. -/
theorem Idle.factoryBranch_resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (z : Idle p (zeroLabelCode α h₀ d : Set W)) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : LocatedFault p α ha h₀ e,
      ∀ f : W, z.factoryBranch (R := R) p α ha h₀ e K f = r.branch p f := by
  obtain ⟨r, hr⟩ := Idle.resolve_columns (R := R) p (zeroLabelCode α h₀ d : Set W) z K
  cases r with
  | copy c =>
    exact ⟨.preliminaryCopy c, fun f => congrArg (fun B => finish p α ha h₀ e B f) hr⟩
  | compiler j c =>
    exact ⟨.preliminaryPredicate j c, fun f => congrArg (fun B => finish p α ha h₀ e B f) hr⟩

/-- With ideal earlier preparation and ideal supplied correction, each
declared clocked idle leaves the selected logical-zero factor. The
joint residual amplitude includes both banks and the live reference. -/
theorem Idle.logicalZero [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (z : Idle p (zeroLabelCode α h₀ d : Set W)) (K : Matrix (ZMod p) (ZMod p) ℂ)
    (ψ : R → ℂ) :
    ∃ junk : FactoryOutputRecord R I p → W × W → ℂ,
      ∀ t x v y, correctSlice p α ha h₀ d
        (fun a => (z.factoryBranch p α ha h₀ e K t.report *ᵥ ψ)
          (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch a)) ((x, v), y) =
        polynomialLabelKet α h₀ d 0 x * junk t (v, y) := by
  obtain ⟨r, hr⟩ := Idle.factoryBranch_resolve (R := R) p α ha h₀ e z K
  simpa only [hr] using locatedFault_logicalZero p α ha h₀ e hm hd r ψ

end FTQCLean.AharonovBenOr.FactoryPreliminaryChronology

/-!
## Waits during either private copy-bank allocation

The source word is already present. The actual visit list allocates
one new raw target at each tick, before any copy SUMs run. A wait
acts on the source or a resident raw target in that partial basis.
-/

namespace FTQCLean.AharonovBenOr.FactoryCopyAllocationClock

open AddressedFaultSupport (eval)
open FactoryInitialization (copyGate copyGate_touches FirstTouch)
open RepeatedExtraction (Site Basis wordBasis addressedExtraction faultColumns)
open PreparedFactory

variable {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable (p : ℕ) [Fact p.Prime]

/-- The live source wires at the beginning of either allocation. -/
def sources : Finset (Site I J) := Finset.univ.filter (fun s => s.1 = none)

/-- Every initializer visits a physical target with its own lane and source label. -/
def targets (visits : List (J × I)) : List (Site I J) :=
  visits.map (fun v => (some v.1, v.2))

abbrev Slot (visits : List (J × I)) := BankAllocationClock.Slot sources (targets visits)

/-- Only source coordinates carry amplitudes at the start of this allocation. -/
def sourceEmbedding : DitWord I p ↪ Basis I J p :=
  (⟨fun x => (x, 0), fun _ _ h => congrArg Prod.fst h⟩ :
    DitWord I p ↪ DitWord I p × (J → DitWord I p)).trans wordBasis.symm.toEmbedding

private theorem source_zero_off (visits : List (J × I)) (n : ℕ) (x : DitWord I p) (s : Site I J)
    (h : s ∉ BankAllocationClock.live sources (targets visits) n) :
    sourceEmbedding p x s = 0 := by
  rcases s with ⟨_ | j, i⟩
  · exact (h (Finset.mem_union_left _ (by simp [sources]))).elim
  · rfl

/-- A wait on a separate factor after one of the raw-target initializers. -/
noncomputable def heldColumns {H Y : Type} [Fintype H] [DecidableEq H]
    (visits : List (J × I)) (t : Fin (targets visits).length)
    (M : Matrix Y (Basis I J p) ℂ) (E : Matrix H H ℂ) :
    Matrix (Y × H) (DitWord I p × H) ℂ :=
  let l := BankAllocationClock.live sources (targets visits) (t.val + 1)
  BankAllocationClock.untouchedColumns l
    (sourceEmbedding p) (source_zero_off p visits (t.val + 1)) M E

theorem heldColumns_split {H Y : Type} [Fintype H] [DecidableEq H]
    (visits : List (J × I)) (t : Fin (targets visits).length)
    (M : Matrix Y (Basis I J p) ℂ) (E : Matrix H H ℂ) :
    heldColumns p visits t M E = (M * Matrix.basisInclusion (sourceEmbedding p)) ⊗ₖ E :=
  BankAllocationClock.untouchedColumns_split _ _ _ _ _

/-- Run the original copy SUM list from the true partial raw-bank cut.
Every original source and raw register remains in the output. -/
noncomputable def Slot.columns {visits : List (J × I)} (s : Slot visits)
    (K : Matrix (ZMod p) (ZMod p) ℂ) : Matrix (DitWord I p × (J → DitWord I p)) (DitWord I p) ℂ :=
  let l := BankAllocationClock.live sources (targets visits) (s.tick.val + 1)
  let M := (eval (addressedExtraction (p := p) visits)).submatrix wordBasis.symm id
  BankAllocationClock.columns l (sourceEmbedding p) (source_zero_off p visits (s.tick.val + 1))
    ⟨s.site, s.present⟩ K M

/-- The wait reaches the first actual copy SUM on its original site.
The witness identifies exactly that native cut, with its dirty output. -/
theorem Slot.resolve {visits : List (J × I)} (hvisits : ∀ v, v ∈ visits)
    (s : Slot visits) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : AddressedIdle.Replacement (copyGate p) visits,
      (s.site ∈ (copyGate p r.gate).ports ∧ ∀ g ∈ r.before, s.site ∉ (copyGate p g).ports) ∧
      s.columns p K = faultColumns r.before r.after r.op := by
  let E := ManyBody.placeAt (X := fun _ : Site I J => ZMod p) s.site K
  have hs : E ∈ ManyBody.supportedOperators (fun _ : Site I J => ZMod p) {s.site} :=
    ManyBody.placeAt_mem_supportedOperators _ _
  have hlen : (targets visits).length = visits.length := List.length_map _
  let v := visits[s.tick.val]'(hlen ▸ s.tick.isLt)
  have ht : ∃ w ∈ visits, s.site ∈ (copyGate p w).ports := by
    rcases hs' : s.site with ⟨_ | lane, i⟩
    · refine ⟨(v.1, i), hvisits _, ?_⟩
      simp [copyGate, RepeatedExtraction.extractionGate, FeedbackGate.addressed,
        FeedbackGate.ports]
    · exact ⟨(lane, i), hvisits _, hs' ▸ (copyGate_touches p (lane, i) (lane, i)).mpr rfl⟩
  obtain ⟨t⟩ := FirstTouch.exists_of_mem p (copyGate p) visits s.site ht
  have hr := t.eval_prepend E hs
  let r : AddressedIdle.Replacement (copyGate p) visits :=
    ⟨t.before, t.gate, t.after, t.cut, (copyGate p t.gate).op * E,
      mul_mem (copyGate p t.gate).supported (ManyBody.supportedOperators_mono
        (Finset.singleton_subset_iff.mpr t.touches) hs)⟩
  refine ⟨r, ⟨t.touches, t.untouched⟩, ?_⟩
  ext y x
  rw [Slot.columns, BankAllocationClock.columns_apply, FactoryClockedIdle.copy_address]
  change (eval (visits.map (copyGate p)) * E) (wordBasis.symm y) (sourceEmbedding p x) = _
  rw [hr]
  simp only [r, faultColumns, Matrix.of_apply, FactoryClockedIdle.copy_address]
  rfl

abbrev Preliminary (I : Type) [Fintype I] [DecidableEq I] := Slot (PrivateRejectionFlags.visits I)

abbrev Final (I : Type) [Fintype I] [DecidableEq I] := Slot (PairedReplacement.visits I)

variable [Fintype R] [DecidableEq R]

local notation "W" => DitWord I p
local notation "Held" => PrivateRejectionFlags.LiveData (Spectators R I p) I p
local notation "Copied" => Head R I p × PrivateRejectionFlags.Raw I p
local notation "TRef" => TailReference R I p
local notation "FinalRaw" => I → PairedReplacement.Probe I p
local notation "Input" => TailInput R I p
local notation "Output" => PairedReplacement.Output TRef I p

local instance : DecidableEq (Spectators R I p) := inferInstance
local instance : DecidableEq Held := inferInstance
local instance : DecidableEq (Head R I p) := inferInstance
local instance : DecidableEq Copied := inferInstance
local instance : Fintype (Spectators R I p) := inferInstance
local instance : Fintype Held := inferInstance
local instance : Fintype (Head R I p) := inferInstance
local instance : Fintype Copied := inferInstance
local instance : Fintype (PreBank I p) := inferInstance
local instance : Fintype (WithPreBank R I p) := inferInstance
local instance : DecidableEq (PreBank I p) := inferInstance
local instance : DecidableEq (WithPreBank R I p) := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live TRef I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq Input := inferInstance
local instance : DecidableEq Output := inferInstance
local instance : DecidableEq (TailOutput R I p) := inferInstance
local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype Input := inferInstance
local instance : Fintype Output := inferInstance
local instance : Fintype (TailOutput R I p) := inferInstance

private noncomputable def preliminaryColumns (s : Preliminary I) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    Matrix Copied (Head R I p) ℂ :=
  Matrix.of fun y x => (1 : Matrix Held Held ℂ) y.1.1 x.1 * s.columns p K (y.1.2, y.2) x.2

private noncomputable def finalColumns (s : Final I) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    Matrix (Input × FinalRaw) Input ℂ :=
  Matrix.of fun y x => (1 : Matrix (PairedReplacement.Live TRef I p)
    (PairedReplacement.Live TRef I p) ℂ) y.1.1 x.1 * s.columns p K (y.1.2, y.2) x.2

/-- The preliminary physical suffix reads the actually produced bank,
including the dirty copies induced by an allocation-time wait. -/
noncomputable def preliminaryBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : Preliminary I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  FactoryPreliminaryChronology.finish p α ha h₀ e
    (FactoryPreliminaryChronology.compileAfterCopy p
      (PrivateRejectionFlags.predicateBank p (zeroLabelCode α h₀ d)) * preliminaryColumns p s K) f

/-- The same preliminary copy replacement works in all full factory branches. -/
theorem preliminaryBranch_resolve [Nonempty I] (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : Preliminary I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : PreliminaryCopyCut (I := I) p, ∀ f : W,
      preliminaryBranch (R := R) p α ha h₀ e s K f =
      (LocatedFault.preliminaryCopy (α := α) (ha := ha) (h₀ := h₀) (e := e) r).branch p f := by
  obtain ⟨t, _, ht⟩ := Slot.resolve (I := I) (J := I) (visits := PrivateRejectionFlags.visits I)
    p PrivateRejectionFlags.visits_all s K
  let r : PreliminaryCopyCut (I := I) p :=
    ⟨t.before, t.gate, t.after, t.cut, t.op, t.supported⟩
  refine ⟨r, fun f => ?_⟩
  have hs : s.columns p K = faultColumns r.before r.after r.replacement := ht
  have h : preliminaryColumns (R := R) p s K =
      PrivateRejectionFlags.replacementColumns p Held r.before r.after r.replacement := by
    ext y x
    change (1 : Matrix Held Held ℂ) y.1.1 x.1 * s.columns p K (y.1.2, y.2) x.2 = _
    rw [hs]
    rfl
  unfold preliminaryBranch
  rw [h]
  rfl

/-- The final allocation wait encounters the actual paired predicate,
elementary selection and flag readout after the physical copy circuit. -/
noncomputable def finalBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : Final I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  let B := PairedReplacement.predicateBank p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1))
  let A := ((1 : Matrix Input Input ℂ) ⊗ₖ B) *
    Matrix.basisInclusion (PairedReplacement.allocateBank p)
  (FinalFactoryFault.projectReport p f *
    (ElementaryReplacement.swapColumns p TRef * (A * finalColumns p s K))) *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

/-- The same final copy replacement works in all full factory branches. -/
theorem finalBranch_resolve (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (s : Final I)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : FinalFactoryFault.CopyCut (I := I) p, ∀ f : W,
      finalBranch (R := R) p α ha h₀ e s K f =
        FinalFactoryFault.nativeCopyBranch p α ha h₀ e r f := by
  obtain ⟨t, _, ht⟩ := Slot.resolve (I := Bool × I) (J := I) (visits := PairedReplacement.visits I)
    p (fun _ => by simp [PairedReplacement.visits]) s K
  let r : FinalFactoryFault.CopyCut (I := I) p :=
    ⟨t.before, t.gate, t.after, t.cut, t.op, t.supported⟩
  refine ⟨r, fun f => ?_⟩
  have hs : s.columns p K = faultColumns r.before r.after r.replacement := ht
  have h : finalColumns (R := R) p s K = FinalFactoryFault.copyColumnsWithFault p r := by
    ext y x
    change (1 : Matrix (PairedReplacement.Live TRef I p) (PairedReplacement.Live TRef I p) ℂ)
      y.1.1 x.1 * s.columns p K (y.1.2, y.2) x.2 = _
    rw [hs]
    rfl
  unfold finalBranch FinalFactoryFault.nativeCopyBranch FinalFactoryFault.copyBranch
    FinalFactoryFault.prepareWithCopyFault
  rw [h]

end FTQCLean.AharonovBenOr.FactoryCopyAllocationClock

end
