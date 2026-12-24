/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.VerifiedTarget

/-!
# The factory for the complementary code

The preparation network of the complementary code, and the isometries given by the clean factory.
-/

/-!
## Isometries in the native polynomial factory layouts

The same lift does three jobs: carry untouched quantum registers,
change coordinate layout by equivalences, and implement local matrix
placement before the original flag projection. No Hilbert-space factor
is measured when changing its layout.
-/

section

open Matrix Finset
open scoped Matrix Kronecker

namespace FTQCLean.AharonovBenOr.FactoryProbes

open FTQCLean.CircuitGram

variable {A B S X Y : Type}

theorem lift_isometry [Fintype B] [Finite S] [Fintype Y]
    [DecidableEq S] [DecidableEq A] [DecidableEq X]
    {M : Matrix B A ℂ} (src : X ≃ A × S) (dst : Y ≃ B × S) (hM : Mᴴ * M = 1) :
    (lift M src dst)ᴴ * lift M src dst = 1 := by
  let : Fintype S := Fintype.ofFinite S
  unfold lift
  apply isometry_reindex dst src
  rw [gram_tensorIdentity, hM, Matrix.one_kronecker_one]

theorem lift_conjTranspose [DecidableEq S] (M : Matrix B A ℂ)
    (src : X ≃ A × S) (dst : Y ≃ B × S) :
    (lift M src dst)ᴴ = lift Mᴴ dst src := by
  simp only [lift, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

theorem lift_one [DecidableEq S] [DecidableEq A] [DecidableEq X] (src : X ≃ A × S) :
    lift (1 : Matrix A A ℂ) src src = 1 := by
  rw [lift, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

end FTQCLean.AharonovBenOr.FactoryProbes

namespace FTQCLean.AharonovBenOr.FactoryTerminalClock

open PreparedFactory FTQCLean.CircuitGram
open FactoryProbes (lift_conjTranspose lift_one)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "D" => ZMod p
local notation "Work" => TailOutput R I p
local notation "TRef" => TailReference R I p
local notation "Site" => ElementarySwap.Site I

local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype Work := inferInstance
local instance : Fintype (PairedReplacement.Spectator TRef I p) := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq (PairedReplacement.Live TRef I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Output TRef I p) := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

local instance : DecidableEq (PairedReplacement.Spectator TRef I p) :=
  FinalFactoryFault.finalDecEqRest p

omit [Fintype R] in
theorem portOp_star (s : Site) (E : Matrix D D ℂ) :
    (portOp p (R := R) s E)ᴴ = portOp p s Eᴴ := by
  rw [portOp, portOp, FinalFactoryFault.workOp, FinalFactoryFault.workOp,
    lift_conjTranspose, Matrix.conjTranspose_submatrix, ManyBody.placeAt_conjTranspose]

/-- The actual selected, spare, flag or scratch port gives a unital
matrix homomorphism on the physical output basis. -/
noncomputable def portRingHom (s : Site) : Matrix D D ℂ →+* Matrix Work Work ℂ where
  toFun := portOp p s
  map_zero' := by
    ext x y
    rw [portOp, FinalFactoryFault.workOp_apply]
    simp [ManyBody.placeAt_apply]
  map_one' := by
    rw [portOp, ManyBody.placeAt_one, FinalFactoryFault.workOp, Matrix.submatrix_one_equiv,
      lift_one]
  map_add' E F := by
    ext x y
    simp only [portOp, FinalFactoryFault.workOp_apply, ManyBody.placeAt_add,
      Matrix.add_apply, add_mul]
  map_mul' E F := by
    unfold portOp
    rw [ManyBody.placeAt_mul, FinalFactoryFault.workOp_mul]

/-- Completeness of an arbitrary local family is its original local
effect identity carried through the actual addressed port. -/
theorem portFamily_isTP (s : Site) {K : KrausFamily D D} (hK : K.IsTP) :
    (placeFamily (portRingHom (R := R) p s) K).IsTP :=
  placeFamily_isTP _ (fun E => (portOp_star (R := R) p s E).symm) hK

end FTQCLean.AharonovBenOr.FactoryTerminalClock

end

/-!
## Complementary-code factory preparation and terminal branches

At source degree `k` the addressed paired tail uses dimension `m - k`.
Resource fault proofs use the ideal verifier. With a clean head, the
final copy, predicate, selection and terminal stages have separate
single-location contracts for fixed unnormalized records.
-/

section

open Matrix ManyBody

namespace FTQCLean.AharonovBenOr.RecoveryComplementaryFactory

open PreparedFactory FactoryProbes FactoryOutputRecovery RecoveryFaultLocations
open RecoveryVerifiedTarget
open FactoryTerminalClock
open FinalFactoryFault (projectReport)

variable {I : Type} [Fintype I] [DecidableEq I]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ

variable {R : Type} [Fintype R] [DecidableEq R]

variable {k : ℕ} {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0}

variable {e : Fin k ↪ I}

local notation "TRef" => TailReference R I p
local notation "Work" => TailOutput R I p

local instance : Fintype TRef := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype Work := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance : Fintype (PairedReplacement.Spectator TRef I p) := inferInstance

/-- Recompile the actual native schedule for the complementary
predicate. Only the final private arithmetic segment is replaced. -/
noncomputable def nativeSegments (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) : Schedule.NativeSegments p I :=
  { Schedule.nativeSegments p α ha h₀ e with
    finalArithmetic := (ElementaryReplacement.coordinates I).flatMap
      (fun i => (PairedReplacement.laneSchedule p (zeroLabelCode α h₀ k)
        (reedSolomon α (Fintype.card I - k))).map (.finalPredicate i)) }

/-- The private arithmetic clock labels the recompiled physical gates. -/
theorem finalArithmetic_labels (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) :
    (FactoryCompilerClock.schedule (I := I) p (zeroLabelCode α h₀ k)
      (reedSolomon α (Fintype.card I - k))).map
        (fun x => Schedule.Step.finalPredicate x.1 x.2) =
      (nativeSegments p α ha h₀ e).finalArithmetic :=
  FactoryCompilerClock.schedule_labels p _ _

/-- The corrected selection/readout segment retains its native suffix. -/
noncomputable def terminalPrefix (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) :
    FactoryWireCoverage.TerminalPrefix p ((nativeSegments p α ha h₀ e).steps p) := by
  classical
  unfold nativeSegments Schedule.nativeSegments Schedule.NativeSegments.steps
  refine ⟨_, rfl, ?_⟩
  simp only [FactoryWireClock.retired, List.filterMap_append, List.filterMap_flatMap,
    List.filterMap_map, Function.comp_def, apply_ite]
  simp [FactoryWireClock.retirement]

/-- A resource cut has the same occurrence index and physical label
after recompiling the paired predicate. -/
theorem resource_clock (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (b : FactoryResourceCoverage.BlockTick)
    (t : FactoryResourceClock.Tick p e (FactoryResourceCoverage.Fill p α ha h₀ e)) :
    ∃ q : FactoryWireClock.Occurrence p ((nativeSegments p α ha h₀ e).steps p),
      q.val = (FactoryResourceCoverage.occurrence p α ha h₀ e b t).val ∧
        FactoryWireClock.operation p q = FactoryWireClock.operation p
          (FactoryResourceCoverage.occurrence p α ha h₀ e b t) :=
  by
    let s := nativeSegments p α ha h₀ e
    have hs : s.resources = (Schedule.nativeSegments p α ha h₀ e).resources := by
      simp only [s, nativeSegments]
    exact ⟨FactoryResourceCoverage.occurrenceWithin p α ha h₀ e s hs b t,
      FactoryResourceCoverage.occurrenceWithin_eq p α ha h₀ e s hs b t⟩

/-- The corrected compiler with its flag bank still live, immediately
after the elementary conditional swap. -/
noncomputable def cleanBeforeReadout (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) : Matrix Work R ℂ :=
  ElementaryReplacement.prepareAndReplace p TRef (zeroLabelCode α h₀ k)
    (reedSolomon α (Fintype.card I - k)) *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

/-- The clean branch keeps the physical report projection separate
from the selected word and the original bank. -/
noncomputable def cleanBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (f : W) : Matrix Work R ℂ :=
  projectReport (R := TRef) p f * cleanBeforeReadout (R := R) p α ha h₀ e

theorem cleanBranch_eq (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (f : W) :
    cleanBranch (R := R) p α ha h₀ e f =
      elementaryTail p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k)) f
        (nativeBeforeTail p R α ha h₀ e 0) := by
  simp only [cleanBranch, cleanBeforeReadout, elementaryTail, projectReport,
    ElementaryReplacement.replacementBranch, Matrix.mul_assoc]

private noncomputable def cleanPayload (α : W) (h₀ : ∀ i, α i ≠ 0) (k : ℕ)
    (ψ : R → ℂ) (r : TRef) (raw : PairedReplacement.Probe I p) (v : W) : ℂ :=
  let C := (zeroLabelCode α h₀ k).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - k)).toAddSubgroup
  ψ r.1.1 * syndromeTarget C (fun i => raw (false, i)) *
    syndromeTarget D (fun i => raw (true, i)) * probeProfile p C 0 r.1.2 r.2 *
    syndromeTarget C v

omit [Fintype R] [DecidableEq R] in
private theorem cleanPayload_pair (α : W) (h₀ : ∀ i, α i ≠ 0) (k : ℕ)
    (ψ : R → ℂ) (r : TRef)
    (raw : PairedReplacement.Probe I p) (v : W)
    (h : cleanPayload p α h₀ k ψ r raw v ≠ 0) :
    FinalFactoryFault.validPair p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k))
      raw := by
  let q : W := fun i => raw (false, i)
  let y : W := fun i => raw (true, i)
  let C := (zeroLabelCode α h₀ k).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - k)).toAddSubgroup
  change ψ r.1.1 * syndromeTarget C q * syndromeTarget D y * probeProfile p C 0 r.1.2 r.2 *
    syndromeTarget C v ≠ 0 at h
  constructor
  · by_contra hn
    exact h (by rw [show syndromeTarget C q = 0 from ite_eq_right hn, mul_zero, zero_mul,
      zero_mul, zero_mul])
  · by_contra hn
    exact h (by rw [show syndromeTarget D y = 0 from ite_eq_right hn, mul_zero, zero_mul,
      zero_mul])

omit [Fintype R] [DecidableEq R] in
private theorem cleanPayload_valid (α : W) (h₀ : ∀ i, α i ≠ 0) (k : ℕ)
    (ψ : R → ℂ) (r : TRef)
    (raw : PairedReplacement.Probe I p) (v : W)
    (h : cleanPayload p α h₀ k ψ r raw v ≠ 0) :
    PairedReplacement.reject p (zeroLabelCode α h₀ k)
      (reedSolomon α (Fintype.card I - k)) raw = 0 := by
  let q : W := fun i => raw (false, i)
  let y : W := fun i => raw (true, i)
  obtain ⟨hq, hy⟩ := cleanPayload_pair p α h₀ k ψ r raw v h
  have he : PairedReplacement.packProbe p q y = raw := by
    funext ⟨b, i⟩
    cases b <;> rfl
  rw [← he, PairedReplacement.reject_pack]
  exact ⟨PairedProbe.zip q y, ⟨hq, hy⟩, by simp⟩

/-- Before final copying, a clean head separates the selected word
and produces a payload supported on admissible probe pairs. -/
theorem clean_tailInput (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hk : k < Fintype.card I) (ψ : R → ℂ) :
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id *ᵥ ψ =
      FinalFactoryFault.inputKet p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
        (cleanPayload p α h₀ k ψ) := by
  rw [nativeTailInput_mulVec_of_lt p α ha h₀ e hk]
  funext x
  let C := (zeroLabelCode α h₀ k).toAddSubgroup
  let D := (reedSolomon α (Fintype.card I - k)).toAddSubgroup
  change ψ x.1.1.1.1.1 * syndromeTarget C x.1.1.2 *
    syndromeTarget C (fun i => x.2 (false, i)) * syndromeTarget D (fun i => x.2 (true, i)) *
    probeProfile p C 0 x.1.1.1.1.2 x.1.1.1.2 * syndromeTarget C x.1.2 = _
  simp only [FinalFactoryFault.inputKet, cleanPayload]
  ring

/-- A local replacement in the corrected final paired predicate or
in an elementary swap gate. Includes dirty records and scratch. -/
theorem finalTail_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (fault : FinalFactoryFault.Fault (I := I) p (zeroLabelCode α h₀ k)
      (reedSolomon α (Fintype.card I - k)))
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice (I := I) (R := R) p (fun f =>
        FinalFactoryFault.branch p (zeroLabelCode α h₀ k)
          (reedSolomon α (Fintype.card I - k)) fault f *
        (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id) ψ t) := by
  obtain ⟨j, _, h⟩ := FinalFactoryFault.branch_outputSlice p (zeroLabelCode α h₀ k)
    (reedSolomon α (Fintype.card I - k)) fault
    (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
    (cleanPayload p α h₀ k ψ) (cleanPayload_valid p α h₀ k ψ)
  obtain ⟨E, hE, he, _⟩ := h t.report ((PairedReplacement.flags p t.bank, t.other), t.scratch)
    ((t.reference, t.probes), (PairedReplacement.splitFlags p t.bank).1)
  rw [outputSlice_eq] at he
  unfold branchSlice
  rw [← Matrix.mulVec_mulVec, clean_tailInput p α ha h₀ e hk ψ]
  exact SelectedSupport.of_site p hE he

/-- An idle on an allocated wire of a final arithmetic lane resolves
within that same lane of the complementary compiler. The dirty bank
is propagated through the actual swap and report projection. -/
theorem finalCompiler_wait_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (q : FactoryCompilerClock.Slot (I := I) p (zeroLabelCode α h₀ k)
      (reedSolomon α (Fintype.card I - k))) (K : DitOp)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice (I := I) (R := R) p (fun f =>
        FinalFactoryFault.predicateBranchWithProgram p
          (q.run p (zeroLabelCode α h₀ k) (reedSolomon α (Fintype.card I - k)) K) f *
        (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id) ψ t) := by
  obtain ⟨cut, h⟩ := FactoryCompilerClock.Slot.resolve (I := I) p (zeroLabelCode α h₀ k)
    (reedSolomon α (Fintype.card I - k)) q K
  simp only [h, ← FinalFactoryFault.branch_predicate_eq_program p (zeroLabelCode α h₀ k)
    (reedSolomon α (Fintype.card I - k)) q.lane cut]
  exact finalTail_support p α ha h₀ e hk (.predicate q.lane cut) ψ t

/-- A replacement in the complementary tail's copy network keeps
a clean selected word. The actual paired workspace remains live. -/
theorem finalCopy_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin k ↪ I) (hk : k < Fintype.card I) (fault : FinalFactoryFault.CopyCut (I := I) p)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (fun f =>
        FinalFactoryFault.copyBranch p (zeroLabelCode α h₀ k)
          (reedSolomon α (Fintype.card I - k)) fault f *
        (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id) ψ t) := by
  let SrcCode := zeroLabelCode α h₀ k
  let DualCode := reedSolomon α (Fintype.card I - k)
  let S := syndromeTarget SrcCode.toAddSubgroup
  let u : PairedReplacement.Probe I p → ℂ := fun raw =>
    S (fun i => raw (false, i)) * syndromeTarget (DualCode).toAddSubgroup (fun i => raw (true, i))
  let v : PairedReplacement.Live TRef I p → ℂ := fun x =>
    let r := x.1.1
    ψ r.1.1 * S x.1.2 * probeProfile p (SrcCode).toAddSubgroup 0 r.1.2 r.2 * S x.2
  have hu (raw : PairedReplacement.Probe I p) (h : u raw ≠ 0) :
      FinalFactoryFault.validPair p SrcCode DualCode raw := by
    constructor
    · by_contra hn
      exact h (show u raw = 0 from by
        dsimp only [u]
        rw [show S (fun i => raw (false, i)) = 0 from ite_eq_right hn, zero_mul])
    · by_contra hn
      exact h (show u raw = 0 from by
        dsimp only [u]
        rw [show syndromeTarget (DualCode).toAddSubgroup (fun i => raw (true, i)) = 0
          from ite_eq_right hn, mul_zero])
  have hi : FinalFactoryFault.inputKet p S (cleanPayload p α h₀ k ψ) =
      fun x => u x.2 * v x.1 := by
    funext x
    simp only [FinalFactoryFault.inputKet, cleanPayload, u, v]
    ring
  unfold branchSlice
  rw [← Matrix.mulVec_mulVec, clean_tailInput p α ha h₀ e hk ψ, hi]
  let a := if t.report = 0 ∧ t.scratch = 0 then
    (FinalFactoryFault.copyProbeOp p SrcCode DualCode fault *ᵥ u) (t.probes, t.bank) *
      (ψ t.reference.1.1 * probeProfile p (SrcCode).toAddSubgroup 0 t.reference.1.2 t.reference.2 *
        S t.other) else 0
  have he : (fun x => (FinalFactoryFault.copyBranch p SrcCode DualCode fault t.report *ᵥ
      fun x => u x.2 * v x.1)
      (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch x)) = a • S := by
    funext x
    rw [selectedOutputRow, FinalFactoryFault.copyBranch_separated p SrcCode DualCode fault u v hu]
    unfold a
    split_ifs <;> simp [v]
    ring
  rw [he]
  exact SelectedSupport.clean p _ a

/-- An ideal corrected branch factors the clean selected word for
every fixed report and retained record. -/
theorem clean_selectedScalar (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    ∃ c : ℂ, branchSlice p (cleanBranch (R := R) p α ha h₀ e) ψ t =
      c • syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup := by
  unfold branchSlice
  rw [cleanBranch_eq]
  exact PreparedFactory.ideal_complement_selectedScalar p α ha h₀ e hk ψ t

private theorem beforeReadout_scalar (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I) (ψ : R → ℂ)
    (t : FactoryOutputRecord R I p) :
    ∃ a : ℂ, branchSlice p (fun _ => cleanBeforeReadout (R := R) p α ha h₀ e) ψ t =
      a • syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup := by
  obtain ⟨a, h⟩ := clean_selectedScalar p α ha h₀ e hk ψ
    { t with report := PairedReplacement.flags p t.bank }
  refine ⟨a, ?_⟩
  funext x
  have h' := congrFun h x
  simpa only [branchSlice, cleanBranch, ← Matrix.mulVec_mulVec, projectReport,
    Matrix.mulVec_diagonal, selectedOutputRow, ite_true, one_mul] using h'

/-- The actual terminal tick inserts its local matrix before the
corresponding report check, with the swap already performed. -/
noncomputable def terminalBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (q : Tick I) (K : DitOp) (f : W) :
    Matrix Work R ℂ :=
  FactoryNativeRecovery.terminalColumns (R := R) p q K f *
    cleanBeforeReadout (R := R) p α ha h₀ e

/-- The selected data idle and a fault immediately before a flag's
own readout use their physical operators on the corrected factory. -/
theorem terminal_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I) (q : Tick I) (K : DitOp)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice (I := I) (R := R) p (terminalBranch (R := R) p α ha h₀ e q K) ψ t) := by
  cases q with
  | selectedIdle j =>
    have h (f : W) : terminalBranch (R := R) p α ha h₀ e (.selectedIdle j) K f =
        projectReport (R := TRef) p f *
          (portOp p ((ElementaryReplacement.coordinates I)[j.val], some .data) K *
            cleanBeforeReadout (R := R) p α ha h₀ e) := by
      rw [terminalBranch]
      simp only [FactoryNativeRecovery.terminalColumns, readPart_complete, Matrix.mul_assoc]
    rw [funext h]
    exact projectedGrid_support p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      _ ψ (beforeReadout_scalar p α ha h₀ e hk ψ)
      ((ElementaryReplacement.coordinates I)[j.val], some .data) K t
  | flagReadout j =>
    have h (f : W) : terminalBranch (R := R) p α ha h₀ e (.flagReadout j) K f =
        projectReport (R := TRef) p f *
          (portOp p ((ElementaryReplacement.coordinates I)[j.val], some .reject) K *
            cleanBeforeReadout (R := R) p α ha h₀ e) := by
      rw [terminalBranch, FactoryNativeRecovery.readout_columns, Matrix.mul_assoc]
    rw [funext h]
    exact projectedGrid_support p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      _ ψ (beforeReadout_scalar p α ha h₀ e hk ψ)
      ((ElementaryReplacement.coordinates I)[j.val], some .reject) K t

/-- A wait on an unread flag uses the projection at its own future
readout. The report can change without rerunning selection. -/
theorem unreadFlag_wait_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (q : UnreadFlagSlot I) (K : DitOp) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice (I := I) (R := R) p (fun f =>
      q.columns p K f * cleanBeforeReadout (R := R) p α ha h₀ e) ψ t) := by
  simp only [UnreadFlagSlot.columns_terminal, Matrix.mul_assoc, portOp]
  exact projectedGrid_support p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup) _ ψ
    (beforeReadout_scalar p α ha h₀ e hk ψ) _ K t

/-- An operation on the complete unmeasured spectator factor changes
only the scalar of the selected word in every fixed raw record. This
also applies to a wait transported from before conditional selection. -/
theorem heldOutput_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (E : Matrix (PairedReplacement.Spectator TRef I p)
      (PairedReplacement.Spectator TRef I p) ℂ)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice p (fun f => FactoryClockedIdle.heldOutputOp p E *
        cleanBranch (R := R) p α ha h₀ e f) ψ t) := by
  let S := syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup
  let M := cleanBranch (R := R) p α ha h₀ e t.report *ᵥ ψ
  let v := ((PairedReplacement.flags p t.bank, t.other), t.scratch)
  let s := ((t.reference, t.probes), (PairedReplacement.splitFlags p t.bank).1)
  have h := FactoryClockedIdle.heldOutput_factor p S M E v s (fun u => by
    exact clean_selectedScalar p α ha h₀ e hk ψ ⟨t.report, u.1.1, t.other, u.1.2,
      (PairedReplacement.splitFlags p).symm (u.2, v.1.1), t.scratch⟩)
  obtain ⟨a, ha'⟩ := h
  have he (x : W) : (FinalFactoryFault.registers p).symm ((x, v), s) =
      selectedOutputRow p t.reference t.other t.probes t.bank t.scratch x := by
    change selectedOutputRow p t.reference t.other t.probes
      ((PairedReplacement.splitFlags p).symm (PairedReplacement.splitFlags p t.bank))
      t.scratch x = _
    rw [Equiv.symm_apply_apply]
  unfold branchSlice
  rw [← Matrix.mulVec_mulVec]
  simp only [he] at ha'
  change SelectedSupport p S (fun x =>
    (FactoryClockedIdle.heldOutputOp p E *ᵥ M)
      (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch x))
  rw [ha']
  exact SelectedSupport.clean p S a

/-- A wait on a retained site during the terminal segment. The
chronological slot fixes which flag projections precede the wait. -/
theorem retained_wait_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (q : Slot p I) (K : DitOp)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
      (branchSlice (I := I) (R := R) p (fun f =>
        q.columns p K f * cleanBeforeReadout (R := R) p α ha h₀ e) ψ t) := by
  let S := syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup
  have hterminal (f : W) : q.columns (R := R) p K f * cleanBeforeReadout (R := R) p α ha h₀ e =
      q.wire.op (R := R) p K * cleanBranch (R := R) p α ha h₀ e f := by
    rw [Slot.columns_terminal, Matrix.mul_assoc, cleanBranch]
  rw [funext hterminal]
  have hgrid (w : Wire p I) (z : ElementarySwap.Site I)
      (hz : w.op (R := R) p K = portOp p z K) :
      SelectedSupport p S
        (branchSlice p (fun f => w.op p K * cleanBranch (R := R) p α ha h₀ e f) ψ t) := by
    have h (f : W) : w.op (R := R) p K * cleanBranch (R := R) p α ha h₀ e f =
        projectReport (R := TRef) p f *
          (portOp (R := R) p z K * cleanBeforeReadout (R := R) p α ha h₀ e) := by
      have hc := Wire.commutes_readPart (R := R) p w K (ElementaryReplacement.coordinates I) f
      rw [readPart_complete] at hc
      rw [cleanBranch, ← Matrix.mul_assoc, ← hc.eq, Matrix.mul_assoc, hz]
    rw [funext h]
    exact projectedGrid_support p S _ ψ (beforeReadout_scalar p α ha h₀ e hk ψ) z K t
  cases q.wire with
  | selected i => exact hgrid (.selected i) (i, some .data) rfl
  | spare i => exact hgrid (.spare i) (i, some .target) rfl
  | scratch i => exact hgrid (.scratch i) (i, none) rfl
  | record w =>
    exact heldOutput_support p α ha h₀ e hk (w.op p K) ψ t

/-- The fixed-record operator for a genuinely live terminal wait. -/
noncomputable def terminalWaitBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I)
    (s : FactoryWireCoverage.TerminalWait p I) (K : DitOp) (f : W) : Matrix Work R ℂ :=
  (match s with
   | .spectator q => q.columns (R := R) p K f
   | .unreadFlag q => q.columns (R := R) p K f) * cleanBeforeReadout (R := R) p α ha h₀ e

/-- Every quantum wait in the post-selection segment has an exact
descriptor in the corrected schedule and satisfies the bound for its
actual fixed-record branch. -/
theorem terminal_wait_complete (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin k ↪ I) (hk : k < Fintype.card I)
    (j : FactoryWireClock.Occurrence p ((nativeSegments p α ha h₀ e).steps p))
    (w : FactoryWireClock.Wire p I) (hj : (terminalPrefix p α ha h₀ e).prior.length ≤ j.val)
    (hw : FactoryWireClock.IsWait p j w) (K : DitOp) (ψ : R → ℂ)
    (r : FactoryOutputRecord R I p) :
    ∃ s : FactoryWireCoverage.TerminalWait p I,
      (terminalPrefix p α ha h₀ e).at p (s.tick p) = j ∧
      s.wire p = w ∧ SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ k).toAddSubgroup)
        (branchSlice (R := R) p (terminalWaitBranch (R := R) p α ha h₀ e s K) ψ r) := by
  obtain ⟨s, hs, hwire⟩ := (terminalPrefix p α ha h₀ e).wait_complete p j w hj hw
  refine ⟨s, hs, hwire, ?_⟩
  cases s with
  | spectator q => exact retained_wait_support p α ha h₀ e hk q K ψ r
  | unreadFlag q => exact unreadFlag_wait_support p α ha h₀ e hk q K ψ r

/-- Any of the selected-word contracts above survives the ideal
onsite rotation at the dit-half parameters. -/
theorem dit_rotate_support {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) {s : W → ℂ}
    (h : SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ (2 * d)).toAddSubgroup) s) :
    SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
      ((weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op *ᵥ s) := by
  have hout := rotate_support p .forward (polynomialFourierWeights p α ha h₀) h
  rwa [fourierLayer_forward, ← labelZero_eq,
    polynomialFourier_zeroLabel_twiceDegree_eq_target α ha h₀ hm] at hout

/-- One fault in the appended rotation is a different budget from one
fault in the factory followed by ideal rotation. -/
theorem dit_rotation_fault_support {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    {α : W} {ha : Function.Injective α} {h₀ : ∀ i, α i ≠ 0} {e : Fin (2 * d) ↪ I}
    (i : I) (K : DitOp) (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
      (fourierReplacement .forward (polynomialFourierWeights p α ha h₀) i K *ᵥ
        branchSlice (I := I) (R := R) p (cleanBranch (R := R) p α ha h₀ e) ψ t) := by
  obtain ⟨a, hc⟩ := clean_selectedScalar p α ha h₀ e (by omega) ψ t
  refine faulty_rotation_of_clean p _ i K a ?_
  rw [hc, Matrix.mulVec_smul, ← labelZero_eq,
    polynomialFourier_zeroLabel_twiceDegree_eq_target α ha h₀ hm]

end FTQCLean.AharonovBenOr.RecoveryComplementaryFactory

end

/-!
## The actual clean premeasurement factory is an isometry

The proof follows the native preparation order. It uses normalized
resource kets, finite-coordinate unitary gates and real basis births,
not a trace-preservation assumption on the unknown full factory.
-/

section

open Matrix Finset
open scoped Matrix Kronecker

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes FTQCLean.CircuitGram FTQCLean.ReversibleArithmetic

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "TRef" => TailReference R I p
local notation "Pre" => WithPreBank R I p
local notation "Work" => TailOutput R I p

local instance : Fintype (Spectators R I p) := inferInstance
local instance : Fintype (Head R I p) := inferInstance
local instance : Fintype Pre := inferInstance
local instance : Fintype TRef := inferInstance
local instance : Fintype (TailInput R I p) := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype Work := inferInstance
local instance : DecidableEq (Spectators R I p) := inferInstance
local instance : DecidableEq (Head R I p) := inferInstance
local instance : DecidableEq Pre := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq (TailInput R I p) := inferInstance

private theorem pairSUM_gram : (pairSUM (I := I) p)ᴴ * pairSUM p = 1 := by
  rw [pairSUM_eq]
  exact Matrix.mem_unitaryGroup_iff'.mp (Equiv.Perm.permMatrix_mem_unitaryGroup _)

theorem sum12_isometry : (sum12 (R := R) (I := I) p)ᴴ * sum12 p = 1 := by
  unfold sum12
  exact lift_isometry _ _ (pairSUM_gram p)

theorem sum34_isometry : (sum34 (R := R) (I := I) p)ᴴ * sum34 p = 1 := by
  unfold sum34
  exact lift_isometry _ _ (pairSUM_gram p)

theorem rotate13_isometry (w : I → (ZMod p)ˣ) :
    (rotate13 (R := R) p w)ᴴ * rotate13 p w = 1 := by
  unfold rotate13
  have h := Matrix.mem_unitaryGroup_iff'.mp (weightedFourierCircuit p w).op_mem_unitaryGroup
  exact lift_isometry _ _ (isometry_tensor h h)

theorem undoFirst_isometry (w : I → (ZMod p)ˣ) :
    (undoFirst (R := R) p w)ᴴ * undoFirst p w = 1 := by
  unfold undoFirst
  exact lift_isometry _ _ (Matrix.mem_unitaryGroup_iff'.mp
    (weightedFourierCircuit p w).adjoint.op_mem_unitaryGroup)

/-- The reference remains live while attaching the five source
resources. The fourth may be any independently normalized ket. -/
theorem attachHeadWithFourth_isometry (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (β : W → ℂ)
    (hβ : ∑ x, star (β x) * β x = 1) :
    (attachHeadWithFourth p R α ha h₀ e β)ᴴ * attachHeadWithFourth p R α ha h₀ e β = 1 := by
  classical
  let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
  let A := attachHeadWithFourth p R α ha h₀ e β
  have hA (t : Head R I p) (r : R) :
      A t r = headTensor p (Pi.single r 1) S S S β S t := by
    have h := congrFun (attachHeadWithFourth_mulVec p α ha h₀ e β (Pi.single r 1)) t
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at h
    exact h
  have hn : ∑ x : W, star (S x) * S x = 1 :=
    syndromeTarget_normalized (zeroLabelCode α h₀ d).toAddSubgroup
  ext r r'
  change (Aᴴ * A) r r' = _
  rw [Matrix.mul_apply]
  have hterm (t : Head R I p) :
      Aᴴ r t * A t r' =
        (if t.1.1.1.1.1 = r ∧ t.1.1.1.1.1 = r' then 1 else 0) *
          (star (S t.1.1.1.1.2) * S t.1.1.1.1.2) *
          (star (S t.1.1.1.2) * S t.1.1.1.2) *
          (star (S t.1.1.2) * S t.1.1.2) *
          (star (S t.1.2) * S t.1.2) * (star (β t.2) * β t.2) := by
    simp only [Matrix.conjTranspose_apply, hA, headTensor, Pi.single_apply, star_mul]
    by_cases h : t.1.1.1.1.1 = r <;> by_cases h' : t.1.1.1.1.1 = r' <;>
      simp [h, h'] <;> ring_nf
  let z : R → ℂ := fun a => if a = r ∧ a = r' then 1 else 0
  let w : W → ℂ := fun t => star (S t) * S t
  let v : W → ℂ := fun t => star (β t) * β t
  let g₁ : R × W → ℂ := fun t => z t.1 * w t.2
  let g₂ : (R × W) × W → ℂ := fun t => g₁ t.1 * w t.2
  let g₃ : ((R × W) × W) × W → ℂ := fun t => g₂ t.1 * w t.2
  let g₄ : (((R × W) × W) × W) × W → ℂ := fun t => g₃ t.1 * w t.2
  have attachSum {X Y : Type} [Fintype X] [Fintype Y] (f : X → ℂ) (g : Y → ℂ)
      (hg : ∑ y, g y = 1) : (∑ t : X × Y, f t.1 * g t.2) = ∑ x, f x := by
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hg, mul_one]
  have hzsum : (∑ a, z a) = (1 : Matrix R R ℂ) r r' := by
    unfold z
    rw [Matrix.one_apply]
    by_cases hr : r = r'
    · subst r'
      simp
    · apply (sum_eq_zero fun x _ => ?_).trans (ite_eq_right hr).symm
      exact ite_eq_right (fun h => hr (h.1.symm.trans h.2))
  calc
    _ = ∑ t : Head R I p, g₄ t.1 * v t.2 := sum_congr rfl fun t _ => hterm t
    _ = ∑ t, g₄ t := attachSum g₄ v hβ
    _ = ∑ t, g₃ t := attachSum g₃ w hn
    _ = ∑ t, g₂ t := attachSum g₂ w hn
    _ = ∑ t, g₁ t := attachSum g₁ w hn
    _ = ∑ t, z t := attachSum z w hn
    _ = _ := hzsum

theorem attachHead_zero_isometry (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) :
    (attachHead p R α ha h₀ e 0)ᴴ * attachHead p R α ha h₀ e 0 = 1 := by
  unfold attachHead
  apply attachHeadWithFourth_isometry
  have hshift : (Equiv.addRight (0 : W)) = Equiv.refl W := by
    exact Equiv.ext fun x => add_zero x
  rw [hshift, forwardMatrix_mulVec]
  simp only [Equiv.refl_symm, Equiv.refl_apply, FifthPreparation.preparationOp_zero,
    FactoryProbes.labelZero_eq p]
  exact syndromeTarget_normalized (zeroLabelCode α h₀ d).toAddSubgroup

/-- All gates through the input of the paired tail preserve the Gram
matrix of any isometric head, including the native zero resources. -/
theorem beforeTail_isometry (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) {A : Matrix (Head R I p) R ℂ} (hA : Aᴴ * A = 1) :
    (beforeTail p α ha h₀ d A)ᴴ * beforeTail p α ha h₀ d A = 1 := by
  classical
  unfold beforeTail
  apply isometry_mul (undoFirst_isometry p _)
  apply isometry_mul
  · rw [PrivateRejectionFlags.prepareAndControl_eq]
    exact Matrix.basisInclusion_isIsometry _
  apply isometry_mul (rotate13_isometry p _)
  apply isometry_mul (sum34_isometry p)
  exact isometry_mul (sum12_isometry p) hA

/-- The clean native factory prefix is norm preserving for arbitrary
reference vectors before any flag is read. -/
theorem cleanBeforeReadout_isometry (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) :
    (RecoveryComplementaryFactory.cleanBeforeReadout (R := R) p α ha h₀ e)ᴴ *
      RecoveryComplementaryFactory.cleanBeforeReadout (R := R) p α ha h₀ e = 1 := by
  classical
  unfold RecoveryComplementaryFactory.cleanBeforeReadout
  apply isometry_mul
  · rw [ElementaryReplacement.prepareAndReplace_eq]
    exact @Matrix.basisInclusion_isIsometry Work (TailInput R I p) _
      (ElementaryReplacement.instDecidableEqWithWork p) _ _
  rw [gram_reindex_rows]
  exact beforeTail_isometry p α ha h₀ d (attachHead_zero_isometry p α ha h₀ e)

end FTQCLean.AharonovBenOr.PreparedFactory

end
