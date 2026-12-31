/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ResourceClock

/-!
# Waits during selection and terminal gates

Words retained through scratch allocation and selection, and the waits of the terminal clock.
-/

open Matrix

/-!
## Retained words through scratch allocation and selection

The original paired probes and nonflag compiler workspace are live
before the first scratch initializer. The fourth word and preliminary
bank are also retained. The scratch basis grows at its actual
initializer ticks. The subsequent addressed selection and paired flag
readout leave the held sites accessible in the output record.
-/

section

open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactorySelectionCoverage

/-- The gate list of the selection swap, addressed on the elementary coordinates. -/
noncomputable abbrev gates {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime] :=
  ElementarySwap.addressedSteps p (Fintype.univList I)

end FTQCLean.AharonovBenOr.FactorySelectionCoverage

namespace FTQCLean.AharonovBenOr.FactorySelectionLifetime

open PreparedFactory
open ElementaryReplacement (appendScratch)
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
local instance : DecidableEq (LiveData TRef I p) := inferInstance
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

/-- A held operator at the compiler output passes through scratch
attachment, the elementary selection and the fixed report projector. -/
theorem reportSwap_transport (E : Matrix Held Held ℂ) (f : W) :
    (FinalFactoryFault.projectReport (R := TRef) p f * ElementaryReplacement.swapColumns p TRef :
      Matrix Work Out ℂ) * beforeScratchOp p E =
        heldOutputOp p E *
          (FinalFactoryFault.projectReport (R := TRef) p f *
            ElementaryReplacement.swapColumns p TRef) := by
  let P := FinalFactoryFault.projectReport (R := TRef) p f
  let V := FinalFactoryFault.workOp (R := TRef) p (eval (FactorySelectionCoverage.gates (I := I) p))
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
  | scratch (t : Fin (Fintype.univList I).length)
  | selection (t : Fin (FactorySelectionCoverage.gates (I := I) p).length)

/-- The actual operation immediately preceding the declared idle. -/
noncomputable def Tick.step : Tick p I → Schedule.Step I p
  | .scratch j => .initializeSwapScratch (Fintype.univList I)[j.val]
  | .selection j => .swap (FactorySelectionCoverage.gates (I := I) p)[j.val]

/-- Both tick families name occurrences of the same native chronology. -/
theorem Tick.step_mem (t : Tick p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) :
    t.step p ∈ Schedule.nativeSchedule p α ha h₀ e := by
  cases t with
  | scratch j =>
    simpa only [Tick.step, Initializer.step] using
      (Initializer.step_mem p α ha h₀ e (.scratch (Fintype.univList I)[j.val]))
  | selection j =>
    have h : Schedule.Step.swap (p := p) (FactorySelectionCoverage.gates (I := I) p)[j.val] ∈
        (FactorySelectionCoverage.gates (I := I) p).map Schedule.Step.swap :=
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
    | .scratch j => V (eval (FactorySelectionCoverage.gates (I := I) p)) * scratchWaitColumns p
        (j.val + 1) E
    | .selection j =>
      V (eval ((FactorySelectionCoverage.gates (I := I) p).drop (j.val + 1))) * heldOutputOp p E *
        (V (eval ((FactorySelectionCoverage.gates (I := I) p).take (j.val + 1))) * A)

/-- Each local spectator replacement is an operator on the same retained
physical record in each unnormalized branch. The selected data, active
flags and scratch pass through the complete original schedule. -/
theorem waitBranch_terminal (t : Tick p I) (E : Matrix Held Held ℂ) (f : W) :
    waitBranch p t E f = heldOutputOp p E *
      (FinalFactoryFault.projectReport p f * ElementaryReplacement.swapColumns p TRef) := by
  let V := FinalFactoryFault.workOp (I := I) (R := TRef) p
  let A := Matrix.basisInclusion (appendScratch (I := I) (R := TRef) p)
  let gs := FactorySelectionCoverage.gates (I := I) p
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

end

/-!
## Nonflag waits in the terminal factory clock

After elementary selection, the native suffix contains the selected
word's identity delays and individual computational flag readouts.
Splitting the readout instrument at one tick keeps the already recorded
outcomes fixed. The nonflag wires remain in the output basis throughout.
-/

namespace FTQCLean.AharonovBenOr.FactoryTerminalClock

open PreparedFactory
open FactoryClockedIdle (heldOutputOp heldOutput_offFlag)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "TRef" => TailReference R I p
local notation "Work" => TailOutput R I p
local notation "Held" => PairedReplacement.Spectator TRef I p
local notation "Site" => ElementarySwap.Site I
local notation "Grid" => ElementarySwap.Basis I p

local instance : Fintype (PreBank I p) := inferInstance
local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Probe I p) := inferInstance
local instance : Fintype (LiveData TRef I p) := inferInstance
local instance : Fintype (TailInput R I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype (PairedReplacement.Output TRef I p) := inferInstance
local instance : Fintype Work := inferInstance
local instance : Fintype (PairedReplacement.LaneSite I p) := inferInstance

local instance : Fintype {s : PairedReplacement.LaneSite I p //
    s ≠ PrivateRejectionFlags.flagSite p} := inferInstance

local instance : Fintype (PairedReplacement.SpareBank I p) := inferInstance
local instance : Fintype Held := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

private def flags (y : Work) : W := PairedReplacement.flags p y.1.2

/-- A fixed-record amplitude projector for the flags measured in a
particular part of the native readout. Other flags remain live. -/
noncomputable def readPart (is : List I) (f : W) : Matrix Work Work ℂ :=
  Matrix.diagonal fun y => if ∀ i ∈ is, flags p y i = f i then 1 else 0

/-- The sequential fixed-record projectors implement the readout of
the combined port list. This also identifies each singleton gate cut. -/
theorem readPart_append (pre post : List I) (f : W) :
    readPart (R := R) p post f * readPart p pre f = readPart p (pre ++ post) f := by
  rw [readPart, readPart, readPart, Matrix.diagonal_mul_diagonal]
  congr 1
  funext y
  have h : (∀ i ∈ pre ++ post, flags p y i = f i) ↔
      (∀ i ∈ pre, flags p y i = f i) ∧ (∀ i ∈ post, flags p y i = f i) := by
    simp only [List.mem_append, or_imp, forall_and]
  change (if ∀ i ∈ post, flags p y i = f i then (1 : ℂ) else 0) *
    (if ∀ i ∈ pre, flags p y i = f i then 1 else 0) =
    (if ∀ i ∈ pre ++ post, flags p y i = f i then 1 else 0)
  simp only [h, mul_ite, mul_one, mul_zero, ite_and]

omit [Fintype R] in
/-- Measuring all the native flags agrees with the factory's existing
fixed-report instrument. -/
theorem readPart_complete (f : W) :
    readPart (R := R) p (Fintype.univList I) f = FinalFactoryFault.projectReport p f := by
  unfold readPart FinalFactoryFault.projectReport
  congr 1
  funext y
  have h : (∀ i ∈ Fintype.univList I, flags p y i = f i) ↔ flags p y = f := by
    simp only [Fintype.univList, Finset.mem_toList, Finset.mem_univ, true_implies]
    exact ⟨funext, congrFun⟩
  exact if_congr h rfl rfl

/-- Retained sites after selection. The flags have their separate
readout model. The first and spare data labels refer to physical
output ports, after the possible elementary swap. -/
inductive Wire (I : Type) [Fintype I] where
  | record (w : FactorySelectionLifetime.Wire p I)
  | selected (i : I)
  | spare (i : I)
  | scratch (i : I)

noncomputable def portOp (s : Site) (K : DitOp) : Matrix Work Work ℂ :=
  FinalFactoryFault.workOp p (ManyBody.placeAt (X := fun _ : Site => ZMod p) s K)

/-- The physical one-dit operator on the named retained wire. -/
noncomputable def Wire.op (w : Wire p I) (K : DitOp) : Matrix Work Work ℂ :=
  match w with
  | .record t => heldOutputOp p (t.op p K)
  | .selected i => portOp p (i, some .data) K
  | .spare i => portOp p (i, some .target) K
  | .scratch i => portOp p (i, none) K

omit [Fintype R] in
private theorem portOp_offFlag (s : Site) (hs : s.2 ≠ some .reject) (K : DitOp)
    (y x : Work) (h : flags p y ≠ flags p x) : portOp p s K y x = 0 := by
  unfold portOp
  rw [FinalFactoryFault.workOp_apply, ManyBody.placeAt_apply]
  have hg : ¬ ∀ t : Site, t ≠ s →
      ElementarySwap.withScratch p (PairedReplacement.layout p y.1).2 y.2 t =
        ElementarySwap.withScratch p (PairedReplacement.layout p x.1).2 x.2 t := by
    intro he
    apply h
    funext i
    exact he (i, some .reject) (fun eq => hs (congrArg Prod.snd eq).symm)
  rw [ite_eq_right hg, zero_mul]

omit [Fintype R] in
private theorem Wire.offFlag (w : Wire p I) (K : DitOp) (y x : Work)
    (h : flags p y ≠ flags p x) : w.op p K y x = 0 := by
  cases w with
  | record w => exact heldOutput_offFlag p (w.op p K) y x h
  | selected i => exact portOp_offFlag p (i, some .data) (by simp) K y x h
  | spare i => exact portOp_offFlag p (i, some .target) (by simp) K y x h
  | scratch i => exact portOp_offFlag p (i, none) (by simp) K y x h

private theorem commutes_readPart_of_preserves (E : Matrix Work Work ℂ) (is : List I) (f : W)
    (hE : ∀ y x, E y x ≠ 0 → ∀ i ∈ is, flags p y i = flags p x i) :
    Commute (readPart p is f) E := by
  apply Matrix.ext
  intro y x
  rw [readPart, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases he : E y x = 0
  · rw [he, mul_zero, zero_mul]
  · have h : (∀ i ∈ is, flags p y i = f i) ↔ (∀ i ∈ is, flags p x i = f i) :=
      ⟨fun hy i hi => (hE y x he i hi).symm.trans (hy i hi),
        fun hx i hi => (hE y x he i hi).trans (hx i hi)⟩
    rw [if_congr h rfl rfl, mul_comm]

/-- Every retained-wire operation commutes with even a partial readout
because its nonzero entries preserve every physical flag value. -/
theorem Wire.commutes_readPart (w : Wire p I) (K : DitOp) (is : List I) (f : W) :
    Commute (readPart (R := R) p is f) (w.op p K) :=
  commutes_readPart_of_preserves p (w.op p K) is f fun y x he i _ =>
    congrFun (not_ne_iff.mp fun h => he (w.offFlag p K y x h)) i

/-- A flag operation also commutes with the readouts of other flags. -/
theorem flag_commutes_readPart (j : I) (K : DitOp) (is : List I) (f : W) (hj : j ∉ is) :
    Commute (readPart (R := R) p is f) (portOp p (j, some .reject) K) := by
  apply commutes_readPart_of_preserves
  intro y x he i hi
  have he' : ∀ t : Site, t ≠ (j, some .reject) →
      ElementarySwap.withScratch p (PairedReplacement.layout p y.1).2 y.2 t =
        ElementarySwap.withScratch p (PairedReplacement.layout p x.1).2 x.2 t := by
    by_contra h
    apply he
    rw [portOp, FinalFactoryFault.workOp_apply, ManyBody.placeAt_apply, ite_eq_right h, zero_mul]
  exact he' (i, some .reject) fun h => by
    have hij : i = j := congrArg Prod.fst h
    exact hj (hij ▸ hi)

/-- An occurrence of either native selected delay or native flag readout. -/
inductive Tick (I : Type) [Fintype I] where
  | selectedIdle (j : Fin (Fintype.univList I).length)
  | flagReadout (j : Fin (Fintype.univList I).length)

/-- The active native operation at the tick. -/
noncomputable def Tick.step : Tick I → Schedule.Step I p
  | .selectedIdle j => .selectedIdle (Fintype.univList I)[j.val]
  | .flagReadout j => .flagReadout (Fintype.univList I)[j.val]

/-- Both timed families are the literal suffix of the native factory. -/
theorem Tick.step_mem (t : Tick I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) :
    t.step p ∈ Schedule.nativeSchedule p α ha h₀ e := by
  obtain ⟨pre, hp⟩ := Schedule.nativeSchedule_suffix p α ha h₀ e
  rw [hp]
  cases t with
  | selectedIdle j =>
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨_, List.getElem_mem j.isLt, rfl⟩))
  | flagReadout j =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.getElem_mem j.isLt, rfl⟩)

/-- The flag readout prefix through the active operation. Every selected
idle occurs before the first flag is measured. -/
noncomputable def Tick.before : Tick I → List I
  | .selectedIdle _ => []
  | .flagReadout j => (Fintype.univList I).take (j.val + 1)

/-- The still unread flags when the timed idle acts. -/
noncomputable def Tick.after : Tick I → List I
  | .selectedIdle _ => Fintype.univList I
  | .flagReadout j => (Fintype.univList I).drop (j.val + 1)

omit [DecidableEq I] in
theorem Tick.split (t : Tick I) : t.before ++ t.after = Fintype.univList I := by
  cases t with
  | selectedIdle _ => rfl
  | flagReadout j => exact List.take_append_drop _ _

/-- The spectator idles exclude the active selected site during its
own delay. All declared wires are disjoint from active flag ports. -/
noncomputable def touches (t : Tick I) (w : Wire p I) : Prop :=
  match t, w with
  | .selectedIdle j, .selected i => i = (Fintype.univList I)[j.val]
  | _, _ => False

structure Slot (I : Type) [Fintype I] where
  tick : Tick I
  wire : Wire p I
  disjoint : ¬ touches p tick wire

/-- The physical fixed-report columns with an idle at this cut, after
any readout at the active tick and before the remaining flag checks. -/
noncomputable def Slot.columns (s : Slot p I) (K : DitOp) (f : W) : Matrix Work Work ℂ :=
  readPart p s.tick.after f * s.wire.op p K * readPart p s.tick.before f

/-- An arbitrary local wait on a retained wire acts on that same wire
at the terminal boundary in every unnormalized report branch. -/
theorem Slot.columns_terminal (s : Slot p I) (K : DitOp) (f : W) :
    s.columns (R := R) p K f = s.wire.op p K * FinalFactoryFault.projectReport p f := by
  rw [Slot.columns, (s.wire.commutes_readPart p K s.tick.after f).eq, Matrix.mul_assoc,
    readPart_append, s.tick.split, readPart_complete]

/-- A flag idle at a tick before its own readout. Labels already
reported are kept in the record, outside this quantum wait index. -/
structure UnreadFlagSlot (I : Type) [Fintype I] where
  tick : Tick I
  site : I
  unread : site ∉ tick.before

/-- A physical local flag fault when the flag is still unmeasured. -/
noncomputable def UnreadFlagSlot.columns (s : UnreadFlagSlot I) (K : DitOp) (f : W) :
    Matrix Work Work ℂ :=
  readPart p s.tick.after f * portOp p (s.site, some .reject) K * readPart p s.tick.before f

/-- Other flags have their original outcomes. The faulty operator acts
before the projector on the same flag, independent of the earlier cut. -/
theorem UnreadFlagSlot.columns_terminal (s : UnreadFlagSlot I) (K : DitOp) (f : W) :
    s.columns (R := R) p K f =
      FinalFactoryFault.projectReport p f * portOp p (s.site, some .reject) K := by
  rw [UnreadFlagSlot.columns, Matrix.mul_assoc, (flag_commutes_readPart p s.site K
    s.tick.before f s.unread).eq.symm, ← Matrix.mul_assoc, readPart_append,
    s.tick.split, readPart_complete]

/-- The resolved flag operation is immediately before that flag's own
projector in the native list. All other report steps are the originals. -/
theorem UnreadFlagSlot.columns_at_readout (s : UnreadFlagSlot I) (K : DitOp) (f : W) :
    ∃ pre post : List I, Fintype.univList I = pre ++ s.site :: post ∧
      s.columns (R := R) p K f = readPart p post f *
        (readPart p [s.site] f * portOp p (s.site, some .reject) K) * readPart p pre f := by
  have hm : s.site ∈ Fintype.univList I := by simp [Fintype.univList]
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hm
  have hp : s.site ∉ pre := by
    have hn : (Fintype.univList I).Nodup := Finset.nodup_toList _
    rw [hsplit] at hn
    intro ht
    exact (List.nodup_append.mp hn).2.2 s.site ht s.site (by simp) rfl
  refine ⟨pre, post, hsplit, ?_⟩
  rw [UnreadFlagSlot.columns_terminal, Matrix.mul_assoc (readPart p post f),
    Matrix.mul_assoc (readPart p [s.site] f),
    (flag_commutes_readPart p s.site K pre f hp).eq.symm,
    ← Matrix.mul_assoc (readPart p [s.site] f), readPart_append,
    ← Matrix.mul_assoc (readPart p post f), readPart_append]
  have hc : (pre ++ [s.site]) ++ post = Fintype.univList I := by simpa using hsplit.symm
  rw [hc, readPart_complete]

/-- The native factory through elementary selection, with the paired
flags still in the physical bank awaiting individual readout. -/
noncomputable def beforeReadout (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) : Matrix Work R ℂ :=
  ElementaryReplacement.prepareAndReplace p TRef (zeroLabelCode α h₀ d)
    (reedSolomon α (2 * d + 1)) *
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

/-- The explicit individual-slot branch for an arbitrary reference. -/
noncomputable def Slot.branch (s : Slot p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) (f : W) : Matrix Work R ℂ :=
  s.columns p K f * beforeReadout p α ha h₀ e

/-- The resolved operator is independent of the measured flag word.
The terminal branch retains all original records and scratch. -/
theorem Slot.branch_terminal (s : Slot p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) (f : W) :
    s.branch (R := R) p α ha h₀ e K f =
      s.wire.op p K * nativeFactoryBranch p R α ha h₀ e 0 f := by
  rw [Slot.branch, Slot.columns_terminal, beforeReadout, nativeFactoryBranch, afterTail,
    ElementaryReplacement.publishedBranch, ElementaryReplacement.replacementBranch]
  simp only [FinalFactoryFault.projectReport, Matrix.mul_assoc]

/-- Compose a wait on an unread flag with the actual factory output.
The later read is represented on the flag after its local replacement. -/
noncomputable def UnreadFlagSlot.branch (s : UnreadFlagSlot I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) (f : W) : Matrix Work R ℂ :=
  s.columns p K f * beforeReadout p α ha h₀ e

/-- One intervening flag wait has the same actual branch as a readout
replacement at the named flag, with selection already performed. -/
theorem UnreadFlagSlot.branch_terminal (s : UnreadFlagSlot I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) (f : W) :
    s.branch (R := R) p α ha h₀ e K f = FinalFactoryFault.projectReport p f *
      (portOp p (s.site, some .reject) K * beforeReadout p α ha h₀ e) := by
  rw [UnreadFlagSlot.branch, UnreadFlagSlot.columns_terminal, Matrix.mul_assoc]

end FTQCLean.AharonovBenOr.FactoryTerminalClock

/-!
## Selection ports during scratch initialization

At every scratch initializer the paired flags and both data words
are already present. The scratch sites grow by the native coordinate
prefix. An idle uses the live basis after that initializer and is
eligible only on a different wire. The branch keeps the full paired
report and arbitrary reference, with dirty output scratch retained.
-/

namespace FTQCLean.AharonovBenOr.FactoryScratchClock

open PreparedFactory
open ElementaryReplacement (appendScratch)
open AddressedFaultSupport (eval)
open ElementarySwap (withScratch)
open FactoryResourceClock (live mem_live_succ_and_ne_iff)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "DitOp" => Matrix (ZMod p) (ZMod p) ℂ
local notation "Site" => ElementarySwap.Site I
local notation "Grid" => FlaggedCoupling.Grid I p
local notation "Basis" => ElementarySwap.Basis I p
local notation "Sys" => (fun _ : Site => ZMod p)

/-- The data and physical flag ports are present throughout scratch
allocation. A scratch site exists only within the live prefix. -/
def Present (n : ℕ) : Site → Prop
  | (_, some _) => True
  | (i, none) => i ∈ live n

noncomputable instance (n : ℕ) : DecidablePred (Present (I := I) n) := fun x =>
  match x with
  | (_, some _) => isTrue trivial
  | (i, none) => inferInstanceAs (Decidable (i ∈ live n))

abbrev LiveSite (n : ℕ) := {s : Site // Present n s}

/-- At the initializer tick, a wait may affect exactly a previously
live site. This rules out the active initializer and absent scratch. -/
theorem admissible_iff (n : Fin (Fintype.univList I).length) (s : Site) :
    Present (n.val + 1) s ∧ s ≠ ((Fintype.univList I)[n.val], none) ↔ Present n.val s := by
  rcases s with ⟨i, _ | w⟩
  · simpa only [Present, Ne, Prod.mk.injEq, true_and, and_true] using mem_live_succ_and_ne_iff n i
  · simp [Present]

/-- A disjoint local idle after one native scratch initializer. -/
structure Slot (I : Type) [Fintype I] [DecidableEq I] where
  tick : Fin (Fintype.univList I).length
  site : ElementarySwap.Site I
  resident : Present tick.val site

/-- The physical site in the actual partial basis after this tick. -/
def Slot.liveSite (s : Slot I) : LiveSite (I := I) (s.tick.val + 1) :=
  ⟨s.site, ((admissible_iff s.tick s.site).mpr s.resident).1⟩

/-- Retain the given active grid and initialize the scratch prefix in zero. -/
def initializePrefix (n : ℕ) : Grid ↪ (LiveSite (I := I) n → ZMod p) where
  toFun x s := withScratch p x 0 s.val
  inj' := by
    intro x y h
    funext ⟨i, w⟩
    exact congrFun h ⟨(i, some w), trivial⟩

/-- Composing the prefix with its remaining scratch allocations yields
exactly the full clean scratch attachment on the given active grid. -/
theorem complete_prefix (n : ℕ) (x : Grid) :
    BlankAllocation.appendZero (Present (I := I) n) (initializePrefix p n x) =
      withScratch p x 0 := by
  funext u
  rcases u with ⟨i, _ | w⟩
  · change (if h : Present n (i, none) then (withScratch p x 0) (i, none) else 0) = 0
    split_ifs <;> rfl
  · exact BlankAllocation.appendZero_at (Present n) (initializePrefix p n x) ⟨(i, some w), trivial⟩

/-- Active columns of the physical program. Only the sites in the
prefix exist at the idle. Remaining scratch is then allocated prior
to the genuine selection gate list. -/
noncomputable def Slot.columns (s : Slot I) (K : DitOp) : Matrix Basis Grid ℂ :=
  let n := s.tick.val + 1
  let J := BlankAllocation.appendZero (A := ZMod p) (Present (I := I) n)
  eval (FactorySelectionCoverage.gates (I := I) p) * Matrix.basisInclusion J *
    ManyBody.placeAt (X := fun _ : LiveSite (I := I) n => ZMod p) s.liveSite K *
    Matrix.basisInclusion (initializePrefix p n)

/-- Move a local idle to the full selection input. This works on every
active-grid column, including nonzero flags and entangled data. -/
theorem Slot.columns_apply (s : Slot I) (K : DitOp) (y : Basis) (x : Grid) :
    s.columns p K y x =
      (eval (FactorySelectionCoverage.gates (I := I) p) * ManyBody.placeAt (X := Sys) s.site K) y
          (withScratch p x 0) := by
  rw [Slot.columns, Matrix.mul_basisInclusion_apply]
  rw [BlankAllocation.appendZero_transport_entry, complete_prefix]
  rfl

local notation "TRef" => TailReference R I p
local notation "Held" => PairedReplacement.Spectator TRef I p
local notation "Out" => PairedReplacement.Output TRef I p
local notation "Work" => TailOutput R I p

local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq (PairedReplacement.Probe I p) := inferInstance
local instance : DecidableEq (LiveData TRef I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq (TailInput R I p) := inferInstance
local instance : DecidableEq Out := inferInstance
local instance : DecidableEq Work := inferInstance
local instance : DecidableEq (PairedReplacement.SpareBank I p) := inferInstance
local instance : DecidableEq Held := inferInstance
local instance : Fintype (PreBank I p) := inferInstance
local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype Out := inferInstance
local instance : Fintype Work := inferInstance
local instance : Fintype (TailInput R I p) := inferInstance

/-- Keep the actual reference, original probes, and nonflag work alongside
all physical active columns. -/
noncomputable def Slot.workColumns (s : Slot I) (K : DitOp) : Matrix Work Out ℂ :=
  Matrix.of fun y x =>
    s.columns p K (withScratch p (PairedReplacement.layout p y.1).2 y.2)
      (PairedReplacement.layout p x).2 *
      (1 : Matrix Held Held ℂ) (PairedReplacement.layout p y.1).1 (PairedReplacement.layout p x).1

/-- The very same data, flag, or scratch port acts on the post-allocation
native layout, with the spectator output left in its original basis. -/
theorem Slot.workColumns_eq (s : Slot I) (K : DitOp) :
    s.workColumns (R := R) p K =
      FinalFactoryFault.workOp p (eval (FactorySelectionCoverage.gates (I := I) p) *
        ManyBody.placeAt (X := Sys) s.site K) * Matrix.basisInclusion (appendScratch p) := by
  ext y x
  rw [Matrix.mul_basisInclusion_apply, FinalFactoryFault.workOp_apply, Slot.workColumns,
    Matrix.of_apply, Slot.columns_apply]
  rfl

/-- Apply the idle after the designated physical initializer. Preparation
of the paired bank and the final flag projection are the native ones. -/
noncomputable def Slot.branch (s : Slot I) (C D : Set W) (K : DitOp) (f : W) :
    Matrix Work (TailInput R I p) ℂ :=
  FinalFactoryFault.projectReport p f *
    (s.workColumns p K * PairedReplacement.prepare p TRef C D)

/-- The replacement lies on the original ports of the first selection
gate that touches the wire. All report branches use this one gate. -/
theorem Slot.resolve (s : Slot I) (C D : Set W) (K : DitOp) :
    ∃ r : FinalFactoryFault.SwapCut (I := I) p,
      (s.site ∈ r.gate.ports ∧ ∀ g ∈ r.before, s.site ∉ g.ports) ∧
      ∀ f : W, s.branch (R := R) p C D K f = FinalFactoryFault.branch p C D (.swap r) f := by
  let gs := FactorySelectionCoverage.gates (I := I) p
  let E := ManyBody.placeAt (X := Sys) s.site K
  have ht : ∃ g ∈ gs, s.site ∈ g.ports :=
    ElementarySwap.addressedSteps_touches p (Fintype.univList I) s.site.1
        (by simp [Fintype.univList])
      s.site.2
  have hs : E ∈ ManyBody.supportedOperators Sys {s.site} :=
    ManyBody.placeAt_mem_supportedOperators _ _
  obtain ⟨t⟩ := FactoryInitialization.FirstTouch.exists_of_mem p id gs s.site ht
  have hrun := t.eval_prepend E hs
  simp only [List.map_id, id_eq] at hrun
  let r : FinalFactoryFault.SwapCut (I := I) p :=
    ⟨t.before, t.gate, t.after, t.cut, t.gate.op * E, mul_mem t.gate.supported
      (ManyBody.supportedOperators_mono (Finset.singleton_subset_iff.mpr t.touches) hs)⟩
  refine ⟨r, ⟨t.touches, t.untouched⟩, fun f => ?_⟩
  rw [Slot.branch, Slot.workColumns_eq, FinalFactoryFault.branch_swap_eq_program]
  change _ = FinalFactoryFault.swapBranchWithProgram p C D
    (eval t.after * (t.gate.op * E) * eval t.before) f
  rw [← hrun]
  simp only [FinalFactoryFault.swapBranchWithProgram, Matrix.mul_assoc]
  rfl

/-- The full native factory with one of the declared scratch-stage
waits. Both report banks, dirty scratch and live reference are kept. -/
noncomputable def Slot.factoryBranch (s : Slot I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) (f : W) : Matrix Work R ℂ :=
  s.branch p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) K f *
    (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

/-- Route the actual allocation-time fault into the existing factory
certificate, with a location independent of the retained report. -/
theorem Slot.factoryBranch_resolve [Nonempty I] (s : Slot I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e, ∀ f : W, s.factoryBranch (R := R) p α ha h₀ e K f =
      r.branch p f := by
  obtain ⟨r, _, hr⟩ := s.resolve (R := R) p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) K
  exact ⟨.finalTail (.swap r), fun f => by
    rw [Slot.factoryBranch, hr]
    rfl⟩

/-- Ideal correction produces the logical-zero factor for the selected
output, with the full physical record in the residual amplitude. -/
theorem Slot.logicalZero [Nonempty I] (s : Slot I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (K : DitOp) (ψ : R → ℂ) :
    ∃ junk : FactoryOutputRecord R I p → W × W → ℂ,
      ∀ t x v y, correctSlice p α ha h₀ d
        (fun a => (s.factoryBranch p α ha h₀ e K t.report *ᵥ ψ)
          (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch a)) ((x, v), y) =
        polynomialLabelKet α h₀ d 0 x * junk t (v, y) := by
  obtain ⟨r, hr⟩ := s.factoryBranch_resolve (R := R) p α ha h₀ e K
  simpa only [hr] using locatedFault_logicalZero p α ha h₀ e hm hd r ψ

/-- The two families of live spectator wires at a scratch initializer:
ports of selection and the separately retained physical records. -/
inductive Wait (I : Type) [Fintype I] [DecidableEq I] where
  | selectionPort (slot : Slot I)
  | record (tick : Fin (Fintype.univList I).length) (wire : FactorySelectionLifetime.Wire p I)

/-- A unified full-branch model for waits disjoint from the active
scratch initializer. The choice specifies the physical wire. -/
noncomputable def Wait.factoryBranch (j : Wait p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) (f : W) : Matrix Work R ℂ :=
  match j with
  | .selectionPort s => s.factoryBranch p α ha h₀ e K f
  | .record t w => FactorySelectionLifetime.factoryBranch p α ha h₀ e (.scratch t) w K f

/-- Resolve each declared wait either to a native gate replacement
or to its own retained record site, for the complete fixed-report map. -/
theorem Wait.resolve [Nonempty I] (j : Wait p I) (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (K : DitOp) :
    ∃ r : LocatedFault p α ha h₀ e ⊕ FactorySelectionLifetime.Wire p I, ∀ f : W,
      j.factoryBranch (R := R) p α ha h₀ e K f =
        match r with
        | .inl loc => loc.branch p f
        | .inr w => FactoryClockedIdle.heldOutputOp p (w.op p K) *
            nativeFactoryBranch p R α ha h₀ e 0 f := by
  cases j with
  | selectionPort s =>
    obtain ⟨r, hr⟩ := s.factoryBranch_resolve (R := R) p α ha h₀ e K
    exact ⟨.inl r, hr⟩
  | record t w =>
    exact ⟨.inr w, FactorySelectionLifetime.factoryBranch_terminal p α ha h₀ e (.scratch t) w K⟩

end FTQCLean.AharonovBenOr.FactoryScratchClock
