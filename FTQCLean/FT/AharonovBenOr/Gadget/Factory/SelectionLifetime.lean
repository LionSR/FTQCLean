/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.Initialization
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ResourceClock

/-!
# Retained words through scratch allocation and selection

The original paired probes and nonflag compiler workspace are live
before the first scratch initializer. The fourth word and preliminary
bank are also retained. The scratch basis grows at its actual
initializer ticks. The subsequent addressed selection and paired flag
readout leave the held sites accessible in the output record.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactorySelectionLifetime

open PreparedFactory
open ElementaryReplacement (coordinates appendScratch)
open AddressedFaultSupport (eval eval_append)
open FactoryClockedIdle (heldOutputOp heldOutput_commutes_report)
open FactoryInitialization (Initializer)
open FactoryResourceClock (Partial extendBlank extendBlank_zero)
open PairedReplacement (Spectator)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "TRef" => TailReference R I p
local notation "Held" => Spectator TRef I p
local notation "Out" => PairedReplacement.Output TRef I p
local notation "Work" => TailOutput R I p
local notation "Active" => W × (W × W) × W
local notation "BankRest" => PairedReplacement.SpareBank I p

local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Live TRef I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq (TailInput R I p) := inferInstance
local instance : DecidableEq Out := inferInstance
local instance : DecidableEq Work := inferInstance
local instance : DecidableEq BankRest := inferInstance
local instance : DecidableEq Held := inferInstance

local instance : Fintype (PreBank I p) := inferInstance
local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.LaneSite I p) := inferInstance
local instance : Fintype {s : PairedReplacement.LaneSite I p //
    s ≠ PrivateRejectionFlags.flagSite p} := inferInstance
local instance : Fintype BankRest := inferInstance
local instance : Fintype Held := inferInstance
local instance : Fintype Out := inferInstance
local instance : Fintype Work := inferInstance
local instance : Fintype (TailInput R I p) := inferInstance

/-- Physical record sites available from the end of the paired predicate
through the final selection. Only the nonflag sites of the paired bank
belong here. The flags participate in selection. -/
inductive Wire (I : Type) [Fintype I] where
  | probe (coordinate : Bool × I)
  | workspace (lane : I) (site : {s : PairedReplacement.LaneSite I p //
      s ≠ PrivateRejectionFlags.flagSite p})
  | earlyRecord (wire : FactoryInverseClock.RecordWire p I)

/-- Place the fault on the named physical factor of the retained record. -/
noncomputable def Wire.op (w : Wire p I) (K : DitOp) : Matrix Held Held ℂ :=
  match w with
  | .probe i => ((1 : Matrix TRef TRef ℂ) ⊗ₖ
      ManyBody.placeAt (X := fun _ : Bool × I => ZMod p) i K) ⊗ₖ (1 : Matrix BankRest BankRest ℂ)
  | .workspace lane s =>
    (1 : Matrix (TRef × PairedReplacement.Probe I p) (TRef × PairedReplacement.Probe I p) ℂ) ⊗ₖ
      AddressedLaneClock.onLane p lane (ManyBody.placeAt
        (X := fun _ : {z : PairedReplacement.LaneSite I p //
          z ≠ PrivateRejectionFlags.flagSite p} => ZMod p) s K)
  | .earlyRecord s => (s.op p K ⊗ₖ (1 : Matrix (PairedReplacement.Probe I p)
      (PairedReplacement.Probe I p) ℂ)) ⊗ₖ (1 : Matrix BankRest BankRest ℂ)

/-- The held operator before any scratch exists. The active flag and data
ports are the same ones as in elementary selection. -/
noncomputable def beforeScratchOp (E : Matrix Held Held ℂ) : Matrix Out Out ℂ :=
  FactoryProbes.lift E (PairedReplacement.layout p) (PairedReplacement.layout p)

omit [Fintype R] [DecidableEq R] in
private theorem active_eq (y x : Out) (v w : W) :
    (FinalFactoryFault.registers p (y, v)).1 = (FinalFactoryFault.registers p (x, w)).1 ↔
      (PairedReplacement.layout p y).2 = (PairedReplacement.layout p x).2 ∧ v = w := by
  constructor
  · intro h
    refine ⟨funext fun ⟨i, s⟩ => ?_, congrArg (fun a : Active => a.2.2) h⟩
    cases s with
    | data => exact congrFun (congrArg (fun a : Active => a.1) h) i
    | reject => exact congrFun (congrArg (fun a : Active => a.2.1.1) h) i
    | target => exact congrFun (congrArg (fun a : Active => a.2.1.2) h) i
  · intro ⟨hg, hw⟩
    change ((fun i => (PairedReplacement.layout p y).2 (i, .data)),
        ((fun i => (PairedReplacement.layout p y).2 (i, .reject)),
          (fun i => (PairedReplacement.layout p y).2 (i, .target))), v) = _
    rw [hg, hw]
    rfl

omit [Fintype R] [DecidableEq R] in
/-- Scratch attachment preserves the held coordinates as physical
coordinates, including when the attached scratch has nonzero entries. -/
theorem heldOutputOp_eq_kronecker (E : Matrix Held Held ℂ) :
    heldOutputOp p E = beforeScratchOp p E ⊗ₖ (1 : Matrix W W ℂ) := by
  ext ⟨y, v⟩ ⟨x, w⟩
  simp only [heldOutputOp, beforeScratchOp, FactoryProbes.lift, Matrix.submatrix_apply,
    Matrix.kronecker_apply, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap, Matrix.one_apply]
  change E (PairedReplacement.layout p y).1 (PairedReplacement.layout p x).1 *
      (if (FinalFactoryFault.registers p (y, v)).1 = (FinalFactoryFault.registers p (x, w)).1
        then 1 else 0) = _
  simp only [active_eq, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : (PairedReplacement.layout p y).2 = (PairedReplacement.layout p x).2 <;>
    by_cases hv : v = w <;> simp [h, hv]

/-- A wait after the first `n` scratch initializers. The middle matrix
has the actual partial scratch basis, and the remaining allocation is
its rectangular embedding into the complete word. -/
noncomputable def scratchWaitColumns (n : ℕ) (E : Matrix Held Held ℂ) : Matrix Work Out ℂ :=
  let before := BlankAllocation.zeroColumn (Partial (I := I) p n)
  let after := Matrix.basisInclusion (extendBlank (I := I) p n)
  ((after ⊗ₖ (1 : Matrix Out Out ℂ)) *
    ((1 : Matrix (Partial (I := I) p n) (Partial (I := I) p n) ℂ) ⊗ₖ beforeScratchOp p E) *
      (before ⊗ₖ (1 : Matrix Out Out ℂ))).submatrix (Equiv.prodComm _ _) (fun x => ((), x))

/-- The hold commutes through every remaining scratch initializer and
acts on the same physical dits after the final blank allocation. -/
theorem scratchWaitColumns_terminal (n : ℕ) (E : Matrix Held Held ℂ) :
    scratchWaitColumns p n E = heldOutputOp p E * Matrix.basisInclusion (appendScratch p) := by
  rw [scratchWaitColumns]
  dsimp only
  rw [HeldRegister.idle_at_cut, BlankAllocation.zeroColumn,
    Matrix.basisInclusion_mul_basisInclusion, heldOutputOp_eq_kronecker]
  ext ⟨y, v⟩ x
  rw [Matrix.mul_basisInclusion_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
    Matrix.kronecker_apply, Matrix.one_apply]
  change (if v = extendBlank (I := I) p n 0 then 1 else 0) * beforeScratchOp p E y x =
    beforeScratchOp p E y x * (if v = 0 then 1 else 0)
  rw [extendBlank_zero, mul_comm]

private theorem held_commutes_work (V : Matrix (ElementarySwap.Basis I p)
    (ElementarySwap.Basis I p) ℂ) (E : Matrix Held Held ℂ) :
    Commute (FinalFactoryFault.workOp p V) (heldOutputOp p E) := by
  have h : heldOutputOp p E = ((1 : Matrix Active Active ℂ) ⊗ₖ E).submatrix
      (FinalFactoryFault.registers p) (FinalFactoryFault.registers p) := by
    ext y x
    simp only [heldOutputOp, FactoryProbes.lift, Matrix.submatrix_apply, Matrix.kronecker_apply,
      Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap]
    exact mul_comm _ _
  unfold Commute SemiconjBy
  simp only [h, FinalFactoryFault.workOp, FactoryProbes.lift, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

private noncomputable abbrev selectionGates := ElementarySwap.addressedSteps p (coordinates I)

/-- A held operator at the compiler output passes through scratch
attachment, the elementary selection and the fixed report projector. -/
theorem reportSwap_transport (E : Matrix Held Held ℂ) (f : W) :
    (FinalFactoryFault.projectReport (R := TRef) p f * ElementaryReplacement.swapColumns p TRef :
      Matrix Work Out ℂ) * beforeScratchOp p E =
        heldOutputOp p E *
          (FinalFactoryFault.projectReport (R := TRef) p f *
            ElementaryReplacement.swapColumns p TRef) := by
  let P := FinalFactoryFault.projectReport (R := TRef) p f
  let V := FinalFactoryFault.workOp (R := TRef) p (eval (selectionGates (I := I) p))
  let A := Matrix.basisInclusion (appendScratch (I := I) (R := TRef) p)
  let H := heldOutputOp p E
  have h : A * beforeScratchOp p E = H * A := by
    ext ⟨y, v⟩ x
    by_cases hv : v = 0
    · subst v
      rw [show (y, 0) = appendScratch p y from rfl, Matrix.basisInclusion_mul_apply_self,
        Matrix.mul_basisInclusion_apply, show H = _ from heldOutputOp_eq_kronecker p E,
        Matrix.kronecker_apply]
      change beforeScratchOp p E y x = beforeScratchOp p E y x * (1 : Matrix W W ℂ) 0 0
      rw [Matrix.one_apply_eq, mul_one]
    · have hno : (y, v) ∉ Set.range (appendScratch (I := I) (R := TRef) p) := by
        rintro ⟨q, hq⟩
        exact hv (congrArg Prod.snd hq).symm
      rw [Matrix.basisInclusion_mul_apply_of_notMem _ _ hno,
        Matrix.mul_basisInclusion_apply, show H = _ from heldOutputOp_eq_kronecker p E,
        Matrix.kronecker_apply]
      change 0 = beforeScratchOp p E y x * (1 : Matrix W W ℂ) v 0
      rw [Matrix.one_apply_ne hv, mul_zero]
  rw [FinalFactoryFault.swapColumns_factor]
  change (P * (V * A)) * beforeScratchOp p E = H * (P * (V * A))
  rw [Matrix.mul_assoc P, Matrix.mul_assoc V, h, ← Matrix.mul_assoc V,
    (held_commutes_work p _ E).eq, Matrix.mul_assoc H, ← Matrix.mul_assoc P,
    (heldOutput_commutes_report p E f).eq, Matrix.mul_assoc]

/-- The active occurrence precedes the idle. Scratch ticks use the
initializer order, while selection ticks use the native addressed list. -/
inductive Tick (I : Type) [Fintype I] [DecidableEq I] where
  | scratch (t : Fin (coordinates I).length)
  | selection (t : Fin (selectionGates (I := I) p).length)

/-- The actual operation immediately preceding the declared idle. -/
noncomputable def Tick.step : Tick p I → Schedule.Step I p
  | .scratch j => .initializeSwapScratch (coordinates I)[j.val]
  | .selection j => .swap (selectionGates (I := I) p)[j.val]

/-- Both tick families name occurrences of the same native chronology. -/
theorem Tick.step_mem (t : Tick p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) :
    t.step p ∈ Schedule.nativeSchedule p α ha h₀ e := by
  cases t with
  | scratch j =>
    simpa only [Tick.step, Initializer.step] using
      (Initializer.step_mem p α ha h₀ e (.scratch (coordinates I)[j.val]))
  | selection j =>
    have h : Schedule.Step.swap (p := p) (selectionGates (I := I) p)[j.val] ∈
        (selectionGates (I := I) p).map Schedule.Step.swap :=
      List.mem_map.mpr ⟨_, List.getElem_mem j.isLt, rfl⟩
    simp [Tick.step, Schedule.nativeSchedule, Schedule.NativeSegments.steps,
      Schedule.nativeSegments, h]

/-- Exact physical columns from the generated paired bank through the
remaining allocation, selection, and chosen report. -/
noncomputable def waitBranch (t : Tick p I) (E : Matrix Held Held ℂ) (f : W) : Matrix Work Out ℂ :=
  let V := FinalFactoryFault.workOp (I := I) (R := TRef) p
  let A := Matrix.basisInclusion (appendScratch (I := I) (R := TRef) p)
  FinalFactoryFault.projectReport p f *
    match t with
    | .scratch j => V (eval (selectionGates (I := I) p)) * scratchWaitColumns p (j.val + 1) E
    | .selection j =>
      V (eval ((selectionGates (I := I) p).drop (j.val + 1))) * heldOutputOp p E *
        (V (eval ((selectionGates (I := I) p).take (j.val + 1))) * A)

/-- Each local spectator replacement is an operator on the same retained
physical record in each unnormalized branch. The selected data, active
flags and scratch pass through the complete original schedule. -/
theorem waitBranch_terminal (t : Tick p I) (E : Matrix Held Held ℂ) (f : W) :
    waitBranch p t E f = heldOutputOp p E *
      (FinalFactoryFault.projectReport p f * ElementaryReplacement.swapColumns p TRef) := by
  let V := FinalFactoryFault.workOp (I := I) (R := TRef) p
  let A := Matrix.basisInclusion (appendScratch (I := I) (R := TRef) p)
  let gs := selectionGates (I := I) p
  let P := FinalFactoryFault.projectReport (R := TRef) p f
  let H := heldOutputOp p E
  have hr : P * H = H * P := (heldOutput_commutes_report p E f).eq
  rw [FinalFactoryFault.swapColumns_factor]
  cases t with
  | scratch j =>
    change P * (V (eval gs) * scratchWaitColumns p (j.val + 1) E) = H * (P * (V (eval gs) * A))
    rw [scratchWaitColumns_terminal, ← Matrix.mul_assoc (V (eval gs)),
      (held_commutes_work p (eval gs) E).eq, Matrix.mul_assoc H, ← Matrix.mul_assoc P H, hr,
      Matrix.mul_assoc]
  | selection j =>
    let pre := gs.take (j.val + 1)
    let post := gs.drop (j.val + 1)
    change P * (V (eval post) * H * (V (eval pre) * A)) = H * (P * (V (eval gs) * A))
    rw [(held_commutes_work p (eval post) E).eq, Matrix.mul_assoc H,
      ← Matrix.mul_assoc (V (eval post)), ← FinalFactoryFault.workOp_mul,
      ← eval_append, List.take_append_drop, ← Matrix.mul_assoc P, hr, Matrix.mul_assoc]

/-- Run preparation and the full factory with one of the declared physical
waits. The actual preliminary and paired records remain in the output. -/
noncomputable def factoryBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Tick p I) (w : Wire p I) (K : DitOp)
    (f : W) : Matrix Work R ℂ :=
  waitBranch p t (w.op p K) f *
    (PairedReplacement.prepare p TRef (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id)

/-- The terminal representative is independent of the paired report and
keeps all amplitudes on the original record and reference. -/
theorem factoryBranch_terminal (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (t : Tick p I) (w : Wire p I) (K : DitOp) (f : W) :
    factoryBranch (R := R) p α ha h₀ e t w K f =
      heldOutputOp p (w.op p K) * nativeFactoryBranch p R α ha h₀ e 0 f := by
  rw [factoryBranch, waitBranch_terminal]
  simp only [nativeFactoryBranch, afterTail, ElementaryReplacement.publishedBranch,
    ElementaryReplacement.replacementBranch, ElementaryReplacement.prepareAndReplace,
    FinalFactoryFault.projectReport, Matrix.mul_assoc]

/-- In every joint record slice, the selected data still has the exact
zero-label ket, with its unnormalized amplitude determined by the fault. -/
theorem factoryBranch_selectedScalar (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (t : Tick p I) (w : Wire p I) (K : DitOp) (ψ : R → ℂ) (f : W)
    (v : (W × W) × W) (s : Held) :
    ∃ c : ℂ, (fun x => (factoryBranch p α ha h₀ e t w K f *ᵥ ψ)
      ((FinalFactoryFault.registers p).symm ((x, v), s))) =
      c • syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
  rw [factoryBranch_terminal, ← Matrix.mulVec_mulVec]
  exact FactoryClockedIdle.heldOutput_selectedScalar p α ha h₀ e hm (w.op p K) ψ f v s

end FTQCLean.AharonovBenOr.FactorySelectionLifetime
