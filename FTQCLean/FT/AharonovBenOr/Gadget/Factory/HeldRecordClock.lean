/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.CouplingRecordClock
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.TerminalClock

/-!
# Held records through preliminary and final arithmetic

The fourth word stays live after the preliminary copy gates. The
preliminary flags still act as coherent controls. After that coupling
the entire preliminary bank and fourth word are carried unchanged
through the final copy and arithmetic programs.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactoryHeldRecordClock

open PreparedFactory
open FactoryPreliminaryChronology (finish)
open FactoryTailChronology (HoldCut waitingBranch compilerDataColumns)
open PairedReplacement (Input Live Probe)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "HeadBasis" => Head R I p
local notation "WithBank" => WithPreBank R I p
local notation "Bank" => PreBank I p
local notation "TR" => TailReference R I p
local notation "Held" => PrivateRejectionFlags.LiveData (Spectators R I p) I p
local notation "TLive" => Live TR I p

local instance : DecidableEq (Spectators R I p) := inferInstance
local instance : DecidableEq HeadBasis := inferInstance
local instance : DecidableEq Bank := inferInstance
local instance : DecidableEq Held := inferInstance
local instance : DecidableEq TR := inferInstance
local instance : DecidableEq TLive := inferInstance
local instance : DecidableEq (Probe I p) := inferInstance
local instance : Fintype HeadBasis := inferInstance
local instance : Fintype (HeadBasis × PrivateRejectionFlags.Raw I p) := inferInstance
local instance : Fintype WithBank := inferInstance
local instance : Fintype Bank := inferInstance
local instance : Fintype (TailInput R I p) := inferInstance
local instance : Fintype (TailOutput R I p) := inferInstance

private noncomputable def compilerWaitColumns {A S B : Type}
    [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]
    (pre post : Matrix B B ℂ) (E : Matrix S S ℂ) (alloc : Matrix (S × B) A ℂ) :
    Matrix (S × B) A ℂ :=
  ((1 : Matrix S S ℂ) ⊗ₖ post) * (E ⊗ₖ (1 : Matrix B B ℂ)) *
    (((1 : Matrix S S ℂ) ⊗ₖ pre) * alloc)

private theorem compilerWaitColumns_transport {A S B : Type}
    [Fintype S] [DecidableEq S] [Fintype B] [DecidableEq B]
    (pre post : Matrix B B ℂ) (E : Matrix S S ℂ) (alloc : Matrix (S × B) A ℂ) :
    compilerWaitColumns pre post E alloc = (E ⊗ₖ (1 : Matrix B B ℂ)) *
      (((1 : Matrix S S ℂ) ⊗ₖ (post * pre)) * alloc) := by
  simp only [compilerWaitColumns, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- Split the preliminary compiler at an actual arithmetic tick after
raw copies and compiler workspace have been allocated. -/
noncomputable def preliminaryColumns (C : Set W)
    (t : FactoryLaneClock.Tick (I := I) p (PrivateRejectionFlags.laneSchedule p C))
    (E : Matrix HeadBasis HeadBasis ℂ) : Matrix WithBank HeadBasis ℂ :=
  let gates := PrivateRejectionFlags.laneSchedule p C
  compilerWaitColumns (FactoryLaneClock.run p (t.before p gates))
    (FactoryLaneClock.run p (t.after p gates)) E
    (Matrix.basisInclusion (PrivateRejectionFlags.allocateBank p) *
      PrivateRejectionFlags.copyColumns p Held)

/-- The arithmetic can commute with any operation on the held head
factor. The raw values supplied to the compiler are the actual copied
values and do not get regenerated after the held fault. -/
theorem preliminaryColumns_transport (C : Set W)
    (t : FactoryLaneClock.Tick (I := I) p (PrivateRejectionFlags.laneSchedule p C))
    (E : Matrix HeadBasis HeadBasis ℂ) :
    preliminaryColumns p C t E = (E ⊗ₖ (1 : Matrix Bank Bank ℂ)) *
      PrivateRejectionFlags.prepare p Held C := by
  rw [preliminaryColumns, compilerWaitColumns_transport, t.ideal]
  simp only [PrivateRejectionFlags.prepare, Matrix.mul_assoc]
  rfl

/-- A fourth-word idle after a preliminary arithmetic gate, followed
by the actual coherent coupling and paired instrument. -/
noncomputable def preliminaryBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : FactoryLaneClock.Tick (I := I) p
      (PrivateRejectionFlags.laneSchedule p (zeroLabelCode α h₀ d : Set W)))
    (i : I) (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  finish p α ha h₀ e (preliminaryColumns p _ t (FactoryCouplingRecordClock.fourthHeadOp p i K)) f

/-- Moving the held fault to the terminal fourth word leaves the exact
coupling controls and the paired report unchanged as operators. -/
theorem preliminaryBranch_terminal (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : FactoryLaneClock.Tick (I := I) p
      (PrivateRejectionFlags.laneSchedule p (zeroLabelCode α h₀ d : Set W)))
    (i : I) (K : DitOp) (f : W) :
    preliminaryBranch (R := R) p α ha h₀ e t i K f =
      ElementaryReplacement.refOutOp (R := TR) (I := I) p
        ((FactoryInverseClock.RecordWire.fourth i).op p K) *
        nativeFactoryBranch p R α ha h₀ e 0 f := by
  rw [preliminaryBranch, preliminaryColumns_transport, finish,
    Matrix.mul_assoc
      (FactoryCouplingRecordClock.fourthHeadOp p i K ⊗ₖ (1 : Matrix Bank Bank ℂ))]
  exact FactoryCouplingRecordClock.fourth_beforeCoupling_terminal p α ha h₀ e i K f

/-- During preliminary workspace allocation the fourth word is
already copied. Its wait leaves the populated raw lanes in place. -/
noncomputable def preliminaryAllocationBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := I) p).length)
    (i : I) (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  finish p α ha h₀ e
    (FactoryWorkspaceClock.heldPreliminary p (zeroLabelCode α h₀ d) t
      (FactoryCouplingRecordClock.fourthHeadOp p i K)) f

theorem preliminaryAllocationBranch_terminal (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := I) p).length)
    (i : I) (K : DitOp) (f : W) :
    preliminaryAllocationBranch (R := R) p α ha h₀ e t i K f =
      ElementaryReplacement.refOutOp (R := TR) (I := I) p
        ((FactoryInverseClock.RecordWire.fourth i).op p K) *
        nativeFactoryBranch p R α ha h₀ e 0 f := by
  rw [preliminaryAllocationBranch, FactoryWorkspaceClock.heldPreliminary_push, finish,
    Matrix.mul_assoc
      (FactoryCouplingRecordClock.fourthHeadOp p i K ⊗ₖ (1 : Matrix Bank Bank ℂ))]
  exact FactoryCouplingRecordClock.fourth_beforeCoupling_terminal p α ha h₀ e i K f

private noncomputable def tailLiveOp (E : Matrix TR TR ℂ) : Matrix TLive TLive ℂ :=
  (E ⊗ₖ (1 : Matrix W W ℂ)) ⊗ₖ (1 : Matrix W W ℂ)

omit [Fintype R] [DecidableEq I] [DecidableEq R] in
private theorem tailLiveOp_eq (E : Matrix TR TR ℂ) :
    tailLiveOp p E ⊗ₖ (1 : Matrix (Probe I p) (Probe I p) ℂ) =
      ElementaryReplacement.refInOp (I := I) p E := by
  classical
  ext ⟨⟨⟨r, a⟩, b⟩, w⟩ ⟨⟨⟨r', a'⟩, b'⟩, w'⟩
  simp only [tailLiveOp, ElementaryReplacement.refInOp, Matrix.submatrix_apply,
    Matrix.kronecker_apply, ElementaryReplacement.refInput, Equiv.coe_fn_mk, Matrix.one_apply,
    Prod.mk.injEq, true_and]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hw : w = w' <;>
    simp [ha, hb, hw]

/-- A held record can wait after any final native copy SUM, or after an
actual paired compiler arithmetic gate. -/
inductive FinalTick (C D : Set W)
  | copy (tick : Fin (PairedReplacement.visits I).length)
  | compiler (tick : FactoryCompilerClock.Tick p C D)

/-- The full final instrument at a physical held cut. The operator
acts on the indicated retained factor independently of live data,
probe, paired compiler state, and final report. -/
noncomputable def FinalTick.branch {C D : Set W} (t : FinalTick p C D)
    (E : Matrix TR TR ℂ) (f : W) : Matrix (TailOutput R I p) (TailInput R I p) ℂ :=
  match t with
  | .copy n => waitingBranch p C D (.raw ⟨n.val + 1, by omega⟩) (tailLiveOp p E) f
  | .compiler t => FinalFactoryFault.projectReport p f *
      (FinalFactoryFault.workOp p
        (AddressedFaultSupport.eval (ElementarySwap.addressedSteps p
          (ElementaryReplacement.coordinates I))) * compilerDataColumns p C D t (tailLiveOp p E))

private theorem waitingBranch_transport (C D : Set W) (c : HoldCut (I := I))
    (E : Matrix TR TR ℂ) (f : W) :
    waitingBranch p C D c (tailLiveOp p E) f =
      ElementaryReplacement.refOutOp (I := I) p E *
        ElementaryReplacement.replacementBranch p TR C D f := by
  rw [FactoryTailChronology.waitingBranch_at_input, tailLiveOp_eq,
    ElementaryReplacement.replacementBranch_ref_transport]

/-- The same record operation can be moved to the output of the final
instrument for every fixed report and any joint input matrix. -/
theorem FinalTick.branch_transport {C D : Set W} (t : FinalTick p C D)
    (E : Matrix TR TR ℂ) (f : W) :
    t.branch p E f = ElementaryReplacement.refOutOp (I := I) p E *
      ElementaryReplacement.replacementBranch p TR C D f := by
  cases t with
  | copy n => exact waitingBranch_transport p C D (.raw ⟨n.val + 1, by omega⟩) E f
  | compiler t =>
    rw [FinalTick.branch, FactoryTailChronology.compilerDataColumns_eq]
    exact waitingBranch_transport p C D .workspace E f

/-- Fourth-word and preliminary-bank sites survive either partial
paired allocation. Earlier flag controls have already acted. -/
theorem allocationBranch_transport (C D : Set W)
    (t : FactoryTailChronology.AllocationTick p I) (E : Matrix TR TR ℂ) (f : W) :
    t.branch p C D (tailLiveOp p E) f = ElementaryReplacement.refOutOp (I := I) p E *
      ElementaryReplacement.replacementBranch p TR C D f := by
  rw [t.branch_eq, waitingBranch_transport]

/-- A fault on one retained early-record wire during either final
private allocation, run through the complete native factory. -/
noncomputable def finalAllocationBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : FactoryTailChronology.AllocationTick p I) (s : FactoryInverseClock.RecordWire p I)
    (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  t.branch p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) (tailLiveOp p (s.op p K)) f *
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

theorem finalAllocationBranch_terminal (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : FactoryTailChronology.AllocationTick p I) (s : FactoryInverseClock.RecordWire p I)
    (K : DitOp) (f : W) :
    finalAllocationBranch p α ha h₀ e t s K f =
      ElementaryReplacement.refOutOp (R := TR) (I := I) p (s.op p K) *
        nativeFactoryBranch p R α ha h₀ e 0 f := by
  rw [finalAllocationBranch, allocationBranch_transport, Matrix.mul_assoc]
  rfl

/-- The actual final gate sequence with one wait on the fourth word
or any preliminary bank site, including a preliminary flag after its
coherent use in coupling. -/
noncomputable def FinalTick.factoryBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : FinalTick p (zeroLabelCode α h₀ d : Set W) (reedSolomon α (2 * d + 1) : Set W))
    (s : FactoryInverseClock.RecordWire p I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  t.branch p (s.op p K) f *
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

theorem FinalTick.factoryBranch_terminal (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : FinalTick p (zeroLabelCode α h₀ d : Set W) (reedSolomon α (2 * d + 1) : Set W))
    (s : FactoryInverseClock.RecordWire p I) (K : DitOp) (f : W) :
    t.factoryBranch p α ha h₀ e s K f =
      ElementaryReplacement.refOutOp (R := TR) (I := I) p (s.op p K) *
        nativeFactoryBranch p R α ha h₀ e 0 f := by
  rw [FinalTick.factoryBranch, FinalTick.branch_transport, Matrix.mul_assoc]
  rfl

local notation "PBank" => PairedReplacement.Bank I p
local notation "POut" => PairedReplacement.Output TR I p
local notation "PInput" => TailInput R I p

local instance : DecidableEq PInput := inferInstance
local instance : DecidableEq (PairedReplacement.SpareBank I p) := inferInstance
local instance : DecidableEq PBank := inferInstance
local instance : Fintype PBank := inferInstance
local instance : Fintype POut := inferInstance
local instance : Fintype (PInput × (I → Probe I p)) := inferInstance

private noncomputable def originalProbeOp (i : Bool × I) (K : DitOp) :
    Matrix PInput PInput ℂ :=
  (1 : Matrix TLive TLive ℂ) ⊗ₖ ManyBody.placeAt (X := fun _ : Bool × I => ZMod p) i K

omit [Fintype R] in
private theorem originalProbeOp_reindex (i : Bool × I) (K : DitOp) :
    originalProbeOp (R := R) p i K ⊗ₖ (1 : Matrix PBank PBank ℂ) =
      FactorySelectionLifetime.beforeScratchOp (R := R) p
        ((FactorySelectionLifetime.Wire.probe i).op p K) := by
  ext ⟨⟨⟨⟨r, a⟩, b⟩, w⟩, bank⟩ ⟨⟨⟨⟨r', a'⟩, b'⟩, w'⟩, bank'⟩
  let split := PairedReplacement.splitFlags (I := I) p
  let M := ManyBody.placeAt (X := fun _ : Bool × I => ZMod p) i K w w'
  have hb : bank = bank' ↔
      (split bank).1 = (split bank').1 ∧ (split bank).2 = (split bank').2 := by
    rw [← Prod.ext_iff]
    exact split.apply_eq_iff_eq.symm
  have hp : FlaggedCoupling.pack p (split bank).2 a b =
      FlaggedCoupling.pack p (split bank').2 a' b' ↔
        a = a' ∧ b = b' ∧ (split bank).2 = (split bank').2 := by
    constructor
    · intro h
      exact ⟨funext fun j => congrFun h (j, .data), funext fun j => congrFun h (j, .target),
        funext fun j => congrFun h (j, .reject)⟩
    · rintro ⟨rfl, rfl, h⟩
      rw [h]
  change ((1 : Matrix TLive TLive ℂ) ((r, a), b) ((r', a'), b') * M) *
      (1 : Matrix PBank PBank ℂ) bank bank' =
    (((1 : Matrix TR TR ℂ) r r' * M) *
      (1 : Matrix (PairedReplacement.SpareBank I p) (PairedReplacement.SpareBank I p) ℂ)
        (split bank).1 (split bank').1) *
      (1 : Matrix (FlaggedCoupling.Grid I p) (FlaggedCoupling.Grid I p) ℂ)
        (FlaggedCoupling.pack p (split bank).2 a b) (FlaggedCoupling.pack p (split bank').2 a' b')
  simp only [Matrix.one_apply, Prod.mk.injEq, hb, hp]
  by_cases hr : r = r' <;> by_cases ha : a = a' <;> by_cases hd : b = b' <;>
    by_cases hw : (split bank).1 = (split bank').1 <;>
    by_cases hf : (split bank).2 = (split bank').2 <;> simp [hr, ha, hd, hw, hf]

/-- The paired predicate uses the allocated bank. The original probes
remain in the input factor while its arithmetic gates run. -/
noncomputable def pairedCompilerColumns (C D : Set W) (t : FactoryCompilerClock.Tick p C D)
    (E : Matrix PInput PInput ℂ) : Matrix POut PInput ℂ :=
  compilerWaitColumns (FactoryCompilerClock.run p (t.before p C D))
    (FactoryCompilerClock.run p (t.after p C D)) E
    (Matrix.basisInclusion (PairedReplacement.allocateBank p) * PairedReplacement.copyColumns p TR)

theorem pairedCompilerColumns_transport (C D : Set W) (t : FactoryCompilerClock.Tick p C D)
    (E : Matrix PInput PInput ℂ) :
    pairedCompilerColumns p C D t E =
      (E ⊗ₖ (1 : Matrix PBank PBank ℂ)) * PairedReplacement.prepare p TR C D := by
  rw [pairedCompilerColumns, compilerWaitColumns_transport, t.ideal]
  simp only [PairedReplacement.prepare, Matrix.mul_assoc]

/-- Execute a partial paired allocation with an arbitrary operation on
the held early record before the rest of the physical tail. -/
noncomputable def finalRecordAllocation (C D : Set W)
    (t : FactoryTailChronology.AllocationTick p I) (E : Matrix TR TR ℂ)
    (f : W) : Matrix (TailOutput R I p) (TailInput R I p) ℂ :=
  t.branch p C D (tailLiveOp p E) f

theorem finalRecordAllocation_terminal (C D : Set W)
    (t : FactoryTailChronology.AllocationTick p I) (E : Matrix TR TR ℂ) (f : W) :
    finalRecordAllocation (R := R) p C D t E f =
      ElementaryReplacement.refOutOp (I := I) p E *
        ElementaryReplacement.replacementBranch p TR C D f :=
  allocationBranch_transport p C D t E f

/-- A wait on an original probe after its copying: insert the fault on
that probe, not on a bank copy or a classical report. The later
predicate and swap still read the unmodified bank copies. -/
noncomputable def allocatedProbeBranch (C D : Set W)
    (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p).length)
    (i : Bool × I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) (TailInput R I p) ℂ :=
  (FinalFactoryFault.projectReport p f * ElementaryReplacement.swapColumns p TR) *
    FactoryWorkspaceClock.heldPaired p C D t (originalProbeOp (R := R) p i K)

theorem allocatedProbeBranch_terminal (C D : Set W)
    (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p).length)
    (i : Bool × I) (K : DitOp) (f : W) :
    allocatedProbeBranch (R := R) p C D t i K f =
      FactoryClockedIdle.heldOutputOp p ((FactorySelectionLifetime.Wire.probe i).op p K) *
        ElementaryReplacement.replacementBranch p TR C D f := by
  rw [allocatedProbeBranch, FactoryWorkspaceClock.heldPaired_push, originalProbeOp_reindex,
    ← Matrix.mul_assoc, FactorySelectionLifetime.reportSwap_transport]
  simp only [ElementaryReplacement.replacementBranch, ElementaryReplacement.prepareAndReplace,
    FinalFactoryFault.projectReport, Matrix.mul_assoc]

/-- Wait on the same probe while the *recompiled* paired arithmetic
uses the copied bank. This takes a tick in the actual supplied schedule. -/
noncomputable def compilerProbeBranch (C D : Set W) (t : FactoryCompilerClock.Tick p C D)
    (i : Bool × I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) (TailInput R I p) ℂ :=
  (FinalFactoryFault.projectReport p f * ElementaryReplacement.swapColumns p TR) *
    pairedCompilerColumns p C D t (originalProbeOp (R := R) p i K)

theorem compilerProbeBranch_terminal (C D : Set W) (t : FactoryCompilerClock.Tick p C D)
    (i : Bool × I) (K : DitOp) (f : W) :
    compilerProbeBranch (R := R) p C D t i K f =
      FactoryClockedIdle.heldOutputOp p ((FactorySelectionLifetime.Wire.probe i).op p K) *
        ElementaryReplacement.replacementBranch p TR C D f := by
  rw [compilerProbeBranch, pairedCompilerColumns_transport, originalProbeOp_reindex,
    ← Matrix.mul_assoc, FactorySelectionLifetime.reportSwap_transport]
  simp only [ElementaryReplacement.replacementBranch, ElementaryReplacement.prepareAndReplace,
    FinalFactoryFault.projectReport, Matrix.mul_assoc]

/-- The original probe survives workspace allocation as an
independent dit, after the copies used by the predicate already exist. -/
noncomputable def pairedProbeAllocationBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p).length)
    (i : Bool × I) (K : DitOp) (f : W) : Matrix (TailOutput R I p) R ℂ :=
  allocatedProbeBranch p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) t i K f *
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

theorem pairedProbeAllocationBranch_terminal (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p).length)
    (i : Bool × I) (K : DitOp) (f : W) :
    pairedProbeAllocationBranch (R := R) p α ha h₀ e t i K f =
      FactoryClockedIdle.heldOutputOp p ((FactorySelectionLifetime.Wire.probe i).op p K) *
        nativeFactoryBranch p R α ha h₀ e 0 f := by
  rw [pairedProbeAllocationBranch, allocatedProbeBranch_terminal, Matrix.mul_assoc]
  rfl

/-- The original probe dit waits after the chosen paired arithmetic
gate. Selection still uses the actual computed paired flags. -/
noncomputable def pairedProbeBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : FactoryCompilerClock.Tick p (zeroLabelCode α h₀ d : Set W)
      (reedSolomon α (2 * d + 1) : Set W)) (i : Bool × I) (K : DitOp) (f : W) :
    Matrix (TailOutput R I p) R ℂ :=
  compilerProbeBranch p _ _ t i K f *
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

theorem pairedProbeBranch_terminal (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (t : FactoryCompilerClock.Tick p (zeroLabelCode α h₀ d : Set W)
      (reedSolomon α (2 * d + 1) : Set W)) (i : Bool × I) (K : DitOp) (f : W) :
    pairedProbeBranch (R := R) p α ha h₀ e t i K f =
      FactoryClockedIdle.heldOutputOp p ((FactorySelectionLifetime.Wire.probe i).op p K) *
        nativeFactoryBranch p R α ha h₀ e 0 f := by
  rw [pairedProbeBranch, compilerProbeBranch_terminal, Matrix.mul_assoc]
  rfl

end FTQCLean.AharonovBenOr.FactoryHeldRecordClock
