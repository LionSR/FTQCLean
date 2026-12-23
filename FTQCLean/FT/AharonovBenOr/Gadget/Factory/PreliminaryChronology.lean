/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.CompilerClock

/-!
# Preliminary copy and predicate idle faults

The raw copy bank is present at the start of copying. The additional
arithmetic workspace is attached only after copying. Each declared
idle is compared at the output of that allocation and compiler
sequence, on arbitrary joint head inputs. The result can be composed
with the real coupling, inverse rotation and paired replacement.

Preliminary flags remain coherent controls and recorded outputs. The
paired flags are read at the original final boundary.
-/

open Matrix
open scoped Kronecker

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
