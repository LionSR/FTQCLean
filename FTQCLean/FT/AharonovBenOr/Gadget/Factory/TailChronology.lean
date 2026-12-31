/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.HeldRegister
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.PrivateClock
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.Initialization

/-!
# Cross-stage clock for the two data blocks at the final factory tail

The same two data blocks are carried through the final copy SUMs,
workspace creation, paired predicate, and scratch creation. They
then enter the addressed elementary selection stage. This clock
charges one idle on a data dit while it is held, including at each
compiler tick. It also covers in-bank and in-selection idles.

The probe factor changes type at each allocation. Its output
records are retained. The report is the original final flag instrument.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactoryTailChronology

open PairedReplacement (Probe Bank Input Output)
open ElementaryReplacement (WithWork appendScratch)
open RepeatedExtraction (addressedExtraction wordBasis)
open AddressedFaultSupport (eval eval_append)

variable {I R : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Copies" => RepeatedExtraction.Basis (Bool × I) I p
local notation "Compiler" => Probe I p × Bank I p
local notation "Payload" => Compiler × W

local instance : DecidableEq (Probe I p) := inferInstance
local instance : DecidableEq (Bank I p) := inferInstance
local instance : DecidableEq (PairedReplacement.SpareBank I p) := inferInstance
local instance : DecidableEq Compiler := inferInstance
local instance : DecidableEq Payload := inferInstance
local instance : Fintype (Bank I p) := inferInstance
local instance : Fintype Compiler := inferInstance
local instance : Fintype Payload := inferInstance

/-- Coordinate chronology across the three allocated probe factors.
A raw cut includes the whole native copy list, from its initial
blank raw bank onward. The compiled bank holds the same raw dits
with its additional private compiler workspace. The selected
scratch factor is introduced only at the last boundary. -/
inductive HoldCut
  | raw (cut : Fin ((PairedReplacement.visits I).length + 1))
  | workspace
  | predicate
  | scratch

/-- Basis of the non-data factor at this chronological cut.
The same data/reference factor is present at every cut. -/
abbrev HoldCut.basis : HoldCut (I := I) → Type
  | .raw _ => Copies
  | .workspace | .predicate => Compiler
  | .scratch => Payload

instance (c : HoldCut (I := I)) : Fintype (c.basis p) := by
  cases c <;> exact inferInstanceAs (Fintype _)

instance (c : HoldCut (I := I)) : DecidableEq (c.basis p) := by
  cases c <;> exact inferInstanceAs (DecidableEq _)

private noncomputable def copySchedule : List (FactoryInitialization.DitGate
    (RepeatedExtraction.Site (Bool × I) I) p) :=
  addressedExtraction (p := p) (PairedReplacement.visits I)

private def rawAlloc : Probe I p ↪ Copies :=
  (⟨fun w => (w, 0), fun _ _ h => congrArg Prod.fst h⟩ :
    Probe I p ↪ Probe I p × (I → Probe I p)).trans wordBasis.symm.toEmbedding

private def workspaceAlloc : Copies ↪ Compiler :=
  wordBasis.toEmbedding.trans
    ⟨fun x => (x.1, fun lane => PrivateRejectionFlags.cleanLane p (x.2 lane)),
      fun _ _ h => Prod.ext (congrArg (fun y : Compiler => y.1) h)
        (funext fun lane => funext fun i =>
          congrArg (fun z : Compiler => z.2 lane (.raw (some i))) h)⟩

private def scratchAlloc : Compiler ↪ Payload :=
  ⟨fun x => (x, 0), fun _ _ h => congrArg Prod.fst h⟩

private noncomputable def predicateOp (C D : Set W) : Matrix Compiler Compiler ℂ :=
  (1 : Matrix (Probe I p) (Probe I p) ℂ) ⊗ₖ PairedReplacement.predicateBank p C D

/-- The native probe operation up to the cut. These are actual
rectangular embeddings and copy/predicate matrices. -/
noncomputable def HoldCut.before (C D : Set W) (c : HoldCut (I := I)) :
    Matrix (c.basis p) (Probe I p) ℂ :=
  let copies := eval (copySchedule (I := I) p) * Matrix.basisInclusion (rawAlloc p)
  let workspace := Matrix.basisInclusion (workspaceAlloc p) * copies
  let computed := predicateOp p C D * workspace
  match c with
  | .raw n => eval ((copySchedule p).take n.val) * Matrix.basisInclusion (rawAlloc p)
  | .workspace => workspace
  | .predicate => computed
  | .scratch => Matrix.basisInclusion (scratchAlloc p) * computed

/-- The eventual probe and scratch output from this exact cut,
before any elementary selection gate acts. -/
noncomputable def HoldCut.after (C D : Set W) (c : HoldCut (I := I)) :
    Matrix Payload (c.basis p) ℂ :=
  let scratch := Matrix.basisInclusion (scratchAlloc p)
  match c with
  | .raw n => scratch * predicateOp p C D * Matrix.basisInclusion (workspaceAlloc p) *
      eval ((copySchedule p).drop n.val)
  | .workspace => scratch * predicateOp p C D
  | .predicate => scratch
  | .scratch => 1

/-- The physical probe output in the rectangular layout before
selection. No flags or raw arithmetic outputs are thrown away. -/
noncomputable def probeProgram (C D : Set W) : Matrix Payload (Probe I p) ℂ :=
  (HoldCut.scratch (I := I)).before p C D

theorem HoldCut.compose (C D : Set W) (c : HoldCut (I := I)) :
    c.after p C D * c.before p C D = probeProgram p C D := by
  cases c with
  | raw n =>
    simp only [HoldCut.before, HoldCut.after, probeProgram]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc
      (eval ((copySchedule (I := I) p).drop n.val)), ← eval_append, List.take_append_drop]
  | workspace => simp only [HoldCut.before, HoldCut.after, probeProgram, Matrix.mul_assoc]
  | predicate => rfl
  | scratch => exact Matrix.one_mul _

variable [DecidableEq R]

local instance : DecidableEq (LiveData R I p) := inferInstance
local instance : DecidableEq (Input R I p) := inferInstance
local instance : DecidableEq (Output R I p) := inferInstance
local instance : DecidableEq (WithWork R I p) := inferInstance

/-- The same physical columns at the factory input and output of
the idle clock, before the addressed replacement gates. -/
def workLayout : WithWork R I p ≃ Payload × LiveData R I p where
  toFun x := (((x.1.1.2, x.1.2), x.2), x.1.1.1)
  invFun x := (((x.2, x.1.1.1), x.1.1.2), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype R]

local instance : Fintype (LiveData R I p) := inferInstance
local instance : Fintype (Input R I p) := inferInstance
local instance : Fintype (Output R I p) := inferInstance
local instance : Fintype (WithWork R I p) := inferInstance

/-- A replacement of a data idle at the declared cut. Only the held
tensor factor sees the replacement. The actual rectangular maps on
both sides still run. -/
noncomputable def heldColumns (C D : Set W) (c : HoldCut (I := I))
    (K : Matrix (LiveData R I p) (LiveData R I p) ℂ) :
    Matrix (WithWork R I p) (Input R I p) ℂ :=
  (((c.after p C D ⊗ₖ (1 : Matrix (LiveData R I p) (LiveData R I p) ℂ)) *
    ((1 : Matrix (c.basis p) (c.basis p) ℂ) ⊗ₖ K) *
    (c.before p C D ⊗ₖ (1 : Matrix (LiveData R I p) (LiveData R I p) ℂ)))).submatrix
      (workLayout p) (Equiv.prodComm _ _)

/-- Normal form for every declared waiting cut, including the two
changed register sizes. No claim about clocks on newly born wires
is needed to move this operator on the already-live data factor. -/
theorem heldColumns_eq (C D : Set W) (c : HoldCut (I := I))
    (K : Matrix (LiveData R I p) (LiveData R I p) ℂ) :
    heldColumns p C D c K = (probeProgram p C D ⊗ₖ K).submatrix
      (workLayout p) (Equiv.prodComm _ _) := by
  rw [heldColumns, HeldRegister.idle_at_cut, c.compose p C D]


private def copied : Probe I p ↪ Copies :=
  (⟨fun w => (w, fun _ => w), fun _ _ h => congrArg Prod.fst h⟩ :
    Probe I p ↪ Probe I p × (I → Probe I p)).trans wordBasis.symm.toEmbedding

private theorem copies_complete :
    eval (copySchedule (I := I) p) * Matrix.basisInclusion (rawAlloc p) =
      Matrix.basisInclusion (copied p) := by
  ext y x
  rw [Matrix.mul_basisInclusion_apply, copySchedule,
    RepeatedExtraction.extraction_eval (PairedReplacement.visits I)
      (Finset.nodup_toList _) (fun _ => by simp [PairedReplacement.visits]),
    Qudit.permMatrix_apply]
  change (if wordBasis y = RepeatedExtraction.repeatedSUM
    (wordBasis (wordBasis.symm (x, (0 : I → Probe I p)))) then 1 else 0) = _
  rw [Equiv.apply_symm_apply]
  simp only [RepeatedExtraction.repeatedSUM, ReversibleArithmetic.controlledAdd_apply, zero_add]
  change _ = if y = wordBasis.symm (x, fun _ => x) then 1 else 0
  exact if_congr wordBasis.eq_symm_apply.symm rfl rfl

private noncomputable def compiled (C D : Set W) : Probe I p ↪ Compiler :=
  ⟨fun x => (x, fun _ => PairedReplacement.finishedLane p C D x),
    fun _ _ h => congrArg Prod.fst h⟩

private theorem predicate_complete (C D : Set W) :
    predicateOp p C D * (Matrix.basisInclusion (workspaceAlloc p) *
      Matrix.basisInclusion (copied p)) = Matrix.basisInclusion (compiled p C D) := by
  ext ⟨w, bank⟩ x
  rw [Matrix.basisInclusion_mul_basisInclusion, Matrix.mul_basisInclusion_apply,
    predicateOp, Matrix.kronecker_apply]
  have h : workspaceAlloc p (copied p x) =
      (x, fun _ : I => PrivateRejectionFlags.cleanLane p x) := by
    unfold workspaceAlloc copied
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
    rfl
  change (1 : Matrix (Probe I p) (Probe I p) ℂ) w
      (workspaceAlloc p (copied p x)).1 *
    PairedReplacement.predicateBank p C D bank (workspaceAlloc p (copied p x)).2 = _
  rw [h, PairedReplacement.predicateBank_entry, Matrix.one_apply]
  change (if w = x then 1 else 0) *
      (if bank = (fun _ => PairedReplacement.finishedLane p C D x) then 1 else 0) =
    if (w, bank) = (x, fun _ => PairedReplacement.finishedLane p C D x) then 1 else 0
  by_cases he : w = x <;> simp [he]

private theorem probeProgram_eq (C D : Set W) :
    probeProgram p C D = Matrix.basisInclusion ((compiled p C D).trans (scratchAlloc p)) := by
  simp only [probeProgram, HoldCut.before]
  rw [copies_complete, predicate_complete, Matrix.basisInclusion_mul_basisInclusion]

/-- A held wait during raw target initialization before the first copy SUM. -/
noncomputable def copyAllocationColumns (C D : Set W)
    (t : Fin (FactoryCopyAllocationClock.targets (PairedReplacement.visits I)).length)
    (K : Matrix (LiveData R I p) (LiveData R I p) ℂ) :
    Matrix (WithWork R I p) (Input R I p) ℂ :=
  let c : HoldCut (I := I) := .raw 0
  let M := FactoryCopyAllocationClock.heldColumns p (PairedReplacement.visits I) t (c.after p C D) K
  M.submatrix (workLayout p) (Equiv.prodComm _ _)

theorem copyAllocationColumns_eq (C D : Set W)
    (t : Fin (FactoryCopyAllocationClock.targets (PairedReplacement.visits I)).length)
    (K : Matrix (LiveData R I p) (LiveData R I p) ℂ) :
    copyAllocationColumns p C D t K = heldColumns p C D (.raw 0) K := by
  rw [copyAllocationColumns]
  dsimp only
  rw [FactoryCopyAllocationClock.heldColumns_split, heldColumns_eq,
    ← (HoldCut.raw (I := I) 0).compose p C D]
  simp only [HoldCut.before, Fin.val_zero, List.take_zero, eval, Matrix.one_mul]
  rfl

/-- Leaving the data idle ideal gives the actual probe preparation
and scratch attachment, entrywise for arbitrary coherent input. -/
theorem heldColumns_one (C D : Set W) (c : HoldCut (I := I)) :
    heldColumns (R := R) p C D c 1 =
      Matrix.basisInclusion (appendScratch p) * PairedReplacement.prepare p R C D := by
  rw [heldColumns_eq, probeProgram_eq, PairedReplacement.prepare_eq,
    Matrix.basisInclusion_mul_basisInclusion, ← HeldRegister.basisInclusion_prodMap]
  ext y x
  change (if workLayout p y = (((compiled p C D).trans (scratchAlloc p)) x.2, x.1)
      then 1 else 0) = if y = appendScratch p (PairedReplacement.prepared p C D x) then 1 else 0
  exact if_congr (show workLayout p y =
      workLayout p (appendScratch p (PairedReplacement.prepared p C D x)) ↔ _ from
        (workLayout p).apply_eq_iff_eq) rfl rfl

/-- Routing the held fault to the scratch boundary, before any active
selection gates have acted. This is valid also on dirty probe records
and live data/reference amplitudes. -/
theorem heldColumns_to_work (C D : Set W) (c : HoldCut (I := I))
    (K : Matrix (LiveData R I p) (LiveData R I p) ℂ) :
    heldColumns p C D c K =
      (((1 : Matrix Payload Payload ℂ) ⊗ₖ K).submatrix (workLayout p) (workLayout p)) *
        (Matrix.basisInclusion (appendScratch p) * PairedReplacement.prepare p R C D) := by
  rw [← heldColumns_one p C D c, heldColumns_eq, heldColumns_eq,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

/-- A held wait on a live factor during paired compiler workspace
initialization, with actual dirty copies supplied to the partial bank. -/
noncomputable def workspaceAllocationColumns (C D : Set W)
    (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p).length)
    (K : Matrix (LiveData R I p) (LiveData R I p) ℂ) :
    Matrix (WithWork R I p) (Input R I p) ℂ :=
  Matrix.basisInclusion (appendScratch p) *
    FactoryWorkspaceClock.heldPaired (X := R) p C D t
      (K ⊗ₖ (1 : Matrix (Probe I p) (Probe I p) ℂ))

theorem workspaceAllocationColumns_eq (C D : Set W)
    (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p).length)
    (K : Matrix (LiveData R I p) (LiveData R I p) ℂ) :
    workspaceAllocationColumns p C D t K = heldColumns p C D .workspace K := by
  rw [workspaceAllocationColumns, FactoryWorkspaceClock.heldPaired_push, heldColumns_to_work,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  ext ⟨y, w⟩ x
  by_cases hw : w = 0
  · subst w
    rw [show (y, 0) = appendScratch p y from rfl, Matrix.basisInclusion_mul_apply_self,
      Matrix.mul_basisInclusion_apply]
    rcases y with ⟨⟨v, a⟩, b⟩
    rcases x with ⟨⟨u, a'⟩, b'⟩
    change ((K v u * (1 : Matrix (Probe I p) (Probe I p) ℂ) a a') *
      (1 : Matrix (Bank I p) (Bank I p) ℂ) b b') =
      (1 : Matrix Payload Payload ℂ) ((a, b), 0) ((a', b'), 0) * K v u
    rw [← Matrix.one_kronecker_one, Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one,
      ← Matrix.one_kronecker_one, Matrix.kronecker_apply]
    ring
  · have hm : (y, w) ∉ Set.range (appendScratch (I := I) (R := R) p) := by
      rintro ⟨z, hz⟩
      exact hw (congrArg Prod.snd hz).symm
    rw [Matrix.basisInclusion_mul_apply_of_notMem _ _ hm, Matrix.mul_basisInclusion_apply]
    change 0 = (1 : Matrix Payload Payload ℂ)
      ((y.1.2, y.2), w) ((x.1.2, x.2), 0) * K y.1.1 x.1.1
    rw [Matrix.one_apply_ne (fun h => hw (congrArg Prod.snd h)), zero_mul]

/-- The two data blocks are present before the final tail begins.
The boolean selects the spare when true and the first block when false. -/
def dataLayout (spare : Bool) : LiveData R I p ≃ W × (R × W) where
  toFun x := if spare then (x.2, x.1) else (x.1.2, (x.1.1, x.2))
  invFun x := if spare then (x.2, x.1) else ((x.2.1, x.1), x.2.2)
  left_inv x := by cases spare <;> rfl
  right_inv x := by cases spare <;> rfl

/-- The same data coordinate in the addressed replacement grid. -/
def dataSite (spare : Bool) (i : I) : ElementarySwap.Site I :=
  (i, some (if spare then .target else .data))

/-- An arbitrary one-dit operator on a declared held data wire, with
the first or spare block, the other data block and reference live. -/
noncomputable def dataWaitOp (spare : Bool) (i : I) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    Matrix (LiveData R I p) (LiveData R I p) ℂ :=
  FactoryProbes.lift (ManyBody.placeAt (X := fun _ : I => ZMod p) i K)
    (dataLayout p spare) (dataLayout p spare)

private def workGrid (x : WithWork R I p) : ElementarySwap.Basis I p :=
  ElementarySwap.withScratch p (PairedReplacement.layout p x.1).2 x.2

omit [Fintype R] [DecidableEq R] in
private theorem workGrid_at (x : WithWork R I p) (spare : Bool) (i : I) :
    workGrid p x (dataSite spare i) = (dataLayout p spare x.1.1.1).1 i := by
  cases spare <;> rfl

omit [Fintype R] [DecidableEq R] in
private theorem workGrid_off (x y : WithWork R I p) (spare : Bool) (i : I) :
    (∀ s ≠ dataSite spare i, workGrid p y s = workGrid p x s) ↔
      y.2 = x.2 ∧ PairedReplacement.flags p y.1.2 = PairedReplacement.flags p x.1.2 ∧
      (dataLayout p spare y.1.1.1).2.2 = (dataLayout p spare x.1.1.1).2.2 ∧
      ∀ j ≠ i, (dataLayout p spare y.1.1.1).1 j = (dataLayout p spare x.1.1.1).1 j := by
  constructor
  · intro h
    refine ⟨funext fun j => h (j, none) (by simp [dataSite]),
      funext fun j => h (j, some .reject) (by cases spare <;> simp [dataSite]), ?_, ?_⟩
    · cases spare
      · exact funext fun j => h (j, some .target) (by simp [dataSite])
      · exact funext fun j => h (j, some .data) (by simp [dataSite])
    · intro j hj
      rw [← workGrid_at p y, ← workGrid_at p x]
      exact h (dataSite spare j) (fun ht => hj (congrArg Prod.fst ht))
  · rintro ⟨hs, hf, ho, hd⟩ ⟨j, port⟩ hn
    rcases port with _ | port
    · exact congrFun hs j
    · cases spare <;> cases port
      · exact hd j (fun e => hn (by simp [dataSite, e]))
      · exact congrFun hf j
      · exact congrFun ho j
      · exact congrFun ho j
      · exact congrFun hf j
      · exact hd j (fun e => hn (by simp [dataSite, e]))

omit [Fintype R] in
/-- Identify the same fault across the change from the held-data
layout to the native selection basis. The physical final flags
are precisely the flag sites already resident in the paired bank. -/
theorem dataWait_workOp (spare : Bool) (i : I) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ((1 : Matrix Payload Payload ℂ) ⊗ₖ dataWaitOp (R := R) p spare i K).submatrix
        (workLayout p) (workLayout p) =
      FinalFactoryFault.workOp p (ManyBody.placeAt
        (X := fun _ : ElementarySwap.Site I => ZMod p) (dataSite spare i) K) := by
  ext y x
  rw [FinalFactoryFault.workOp_apply, Matrix.submatrix_apply, Matrix.kronecker_apply,
    dataWaitOp, FactoryProbes.lift, Matrix.submatrix_apply, Matrix.kronecker_apply]
  change _ = ManyBody.placeAt (dataSite spare i) K (workGrid p y) (workGrid p x) * _
  simp only [ManyBody.placeAt_apply, workGrid_off, workGrid_at]
  simp only [workLayout, Matrix.one_apply, PairedReplacement.layout, Equiv.coe_fn_mk, Prod.mk.injEq]
  let P := (y.1.1.2 = x.1.1.2 ∧ y.1.2 = x.1.2) ∧ y.2 = x.2
  let Q := ∀ j ≠ i, (dataLayout p spare y.1.1.1).1 j = (dataLayout p spare x.1.1.1).1 j
  let L := (dataLayout p spare y.1.1.1).2 = (dataLayout p spare x.1.1.1).2
  let A := y.2 = x.2 ∧
    PairedReplacement.flags p y.1.2 = PairedReplacement.flags p x.1.2 ∧
      (dataLayout p spare y.1.1.1).2.2 = (dataLayout p spare x.1.1.1).2.2 ∧ Q
  let B := (y.1.1.1.1.1 = x.1.1.1.1.1 ∧ y.1.1.2 = x.1.1.2) ∧
    (PairedReplacement.splitFlags p y.1.2).1 = (PairedReplacement.splitFlags p x.1.2).1
  let k := K ((dataLayout p spare y.1.1.1).1 i) ((dataLayout p spare x.1.1.1).1 i)
  change (if P then 1 else 0) * ((if Q then k else 0) * (if L then 1 else 0)) =
    (if A then k else 0) * (if B then 1 else 0)
  have hL : L ↔ y.1.1.1.1.1 = x.1.1.1.1.1 ∧
      (dataLayout p spare y.1.1.1).2.2 = (dataLayout p spare x.1.1.1).2.2 := by
    cases spare <;> exact Iff.of_eq (Prod.mk.injEq _ _ _ _)
  have hbank : y.1.2 = x.1.2 ↔
      (PairedReplacement.splitFlags p y.1.2).1 = (PairedReplacement.splitFlags p x.1.2).1 ∧
      PairedReplacement.flags p y.1.2 = PairedReplacement.flags p x.1.2 := by
    rw [← (PairedReplacement.splitFlags p).apply_eq_iff_eq]
    exact Iff.of_eq (Prod.mk.injEq _ _ _ _)
  have he : (P ∧ Q ∧ L) ↔ (A ∧ B) := by
    simp only [P, A, B, hL, hbank]
    tauto
  calc
    _ = (if P ∧ Q ∧ L then k else 0) := by
      by_cases hp : P <;> by_cases hq : Q <;> by_cases hl : L <;> simp [hp, hq, hl]
    _ = (if A ∧ B then k else 0) := if_congr he rfl rfl
    _ = _ := by by_cases ha : A <;> by_cases hb : B <;> simp [ha, hb]

/-- The actual output branch of a held replacement, with final
selection acting after the fault and the physical flags read last. -/
noncomputable def waitingBranch (C D : Set W) (c : HoldCut (I := I))
    (K : Matrix (LiveData R I p) (LiveData R I p) ℂ) (f : W) :
    Matrix (WithWork R I p) (Input R I p) ℂ :=
  FinalFactoryFault.projectReport p f *
    (FinalFactoryFault.workOp p (eval (ElementarySwap.addressedSteps p (Fintype.univList I))) *
      heldColumns p C D c K)

theorem waitingBranch_one (C D : Set W) (c : HoldCut (I := I)) (f : W) :
    waitingBranch p C D c (1 : Matrix (LiveData R I p) (LiveData R I p) ℂ) f =
      ElementaryReplacement.replacementBranch p R C D f := by
  simp only [waitingBranch, heldColumns_one, ElementaryReplacement.replacementBranch,
    ElementaryReplacement.prepareAndReplace, FinalFactoryFault.swapColumns_factor, Matrix.mul_assoc]
  rfl

/-- A fault on the already-live factor at the input of the tail
has the same joint branch as the corresponding held wait at any of
its copy or allocation cuts. -/
theorem waitingBranch_at_input (C D : Set W) (c : HoldCut (I := I))
    (K : Matrix (LiveData R I p) (LiveData R I p) ℂ) (f : W) :
    waitingBranch p C D c K f = ElementaryReplacement.replacementBranch p R C D f *
      (K ⊗ₖ (1 : Matrix (Probe I p) (Probe I p) ℂ)) := by
  have h : heldColumns p C D c K =
      heldColumns p C D c 1 * (K ⊗ₖ (1 : Matrix (Probe I p) (Probe I p) ℂ)) := by
    rw [heldColumns_eq, heldColumns_eq]
    have hp : K ⊗ₖ (1 : Matrix (Probe I p) (Probe I p) ℂ) =
        ((1 : Matrix (Probe I p) (Probe I p) ℂ) ⊗ₖ K).submatrix
          (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
      ext y x
      simp only [Matrix.kronecker_apply, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap]
      exact mul_comm _ _
    rw [hp, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [← waitingBranch_one p C D c f]
  simp only [waitingBranch, h, Matrix.mul_assoc]

/-- Normalize a held data-wire fault to an actual touching gate of the
same data wire in the elementary selection schedule. The intervening
allocations are discharged before using the addressed relocation rule. -/
theorem waitingBranch_resolve (C D : Set W) (c : HoldCut (I := I))
    (spare : Bool) (i : I) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : FinalFactoryFault.SwapCut (I := I) p, ∀ f : W,
      waitingBranch (R := R) p C D c (dataWaitOp p spare i K) f =
        FinalFactoryFault.branch p C D (.swap r) f := by
  let gs := ElementarySwap.addressedSteps p (Fintype.univList I)
  let E := ManyBody.placeAt (X := fun _ : ElementarySwap.Site I => ZMod p) (dataSite spare i) K
  have ht : ∃ g ∈ gs, dataSite spare i ∈ g.ports :=
    ElementarySwap.addressedSteps_touches p (Fintype.univList I) i (by simp [Fintype.univList])
      (dataSite spare i).2
  have hE : E ∈ ManyBody.supportedOperators (fun _ : ElementarySwap.Site I => ZMod p)
      {dataSite spare i} := ManyBody.placeAt_mem_supportedOperators _ _
  obtain ⟨r, hr⟩ := AddressedIdle.relocate id [] gs hE ht
  have hrun : eval r.after * r.op * eval r.before = eval gs * E := by
    simpa [AddressedIdle.Replacement.run, AddressedFaultSupport.eval] using hr
  refine ⟨⟨r.before, r.gate, r.after, r.cut, r.op, r.supported⟩, ?_⟩
  intro f
  rw [waitingBranch, heldColumns_to_work, dataWait_workOp,
    ← Matrix.mul_assoc (FinalFactoryFault.workOp p (eval gs)), ← FinalFactoryFault.workOp_mul,
    ← hrun, FinalFactoryFault.branch_swap_eq_program]
  rfl

/-- Both allocation ticks in the paired-probe tail have globally
indexed native initializer occurrences. -/
inductive AllocationTick (I : Type) [Fintype I] [DecidableEq I] where
  | copy (t : Fin (FactoryCopyAllocationClock.targets (PairedReplacement.visits I)).length)
  | workspace (t : Fin (FactoryWorkspaceClock.allocationOrder (J := I) (A := Bool × I) p).length)

/-- Replay either partial allocation with a held live-factor operator. -/
noncomputable def AllocationTick.columns (C D : Set W) (t : AllocationTick p I)
    (K : Matrix (LiveData R I p) (LiveData R I p) ℂ) :
    Matrix (WithWork R I p) (Input R I p) ℂ :=
  match t with
  | .copy j => copyAllocationColumns p C D j K
  | .workspace j => workspaceAllocationColumns p C D j K

theorem AllocationTick.columns_eq (C D : Set W) (t : AllocationTick p I)
    (K : Matrix (LiveData R I p) (LiveData R I p) ℂ) :
    t.columns p C D K = heldColumns p C D .workspace K := by
  cases t with
  | copy j => rw [AllocationTick.columns, copyAllocationColumns_eq, heldColumns_eq, heldColumns_eq]
  | workspace j => exact workspaceAllocationColumns_eq p C D j K

noncomputable def AllocationTick.branch (C D : Set W) (t : AllocationTick p I)
    (K : Matrix (LiveData R I p) (LiveData R I p) ℂ) (f : W) :
    Matrix (WithWork R I p) (Input R I p) ℂ :=
  FinalFactoryFault.projectReport p f *
    (FinalFactoryFault.workOp p (eval (ElementarySwap.addressedSteps p (Fintype.univList I))) *
      t.columns p C D K)

theorem AllocationTick.branch_eq (C D : Set W) (t : AllocationTick p I)
    (K : Matrix (LiveData R I p) (LiveData R I p) ℂ) (f : W) :
    t.branch p C D K f = waitingBranch p C D .workspace K f := by
  rw [AllocationTick.branch, t.columns_eq]
  rfl

/-- Either allocated cut on an active data word reaches a native
selection gate on that word. The same cut works for every report. -/
theorem AllocationTick.resolveData (C D : Set W) (t : AllocationTick p I)
    (spare : Bool) (i : I) (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : FinalFactoryFault.SwapCut (I := I) p, ∀ f : W,
      t.branch (R := R) p C D (dataWaitOp p spare i K) f =
        FinalFactoryFault.branch p C D (.swap r) f := by
  obtain ⟨r, hr⟩ := waitingBranch_resolve (R := R) p C D .workspace spare i K
  exact ⟨r, fun f => (t.branch_eq p C D _ f).trans (hr f)⟩

/-- A waiting data slot or an in-selection addressed idle. The waiting
clock includes the copy ticks and the workspace, predicate and scratch
boundaries. See `CompilerIdle` for the internal arithmetic ticks.
Readout and lifetime-changing preparations use their own models. -/
inductive IdleLocation
  | waiting (cut : HoldCut (I := I)) (spare : Bool) (coordinate : I)
  | selection (slot : FactoryClockedIdle.SwapSlot p I)

/-- Exact native tail branch for one declared idle at a fixed
environment output. The report and all physical outputs stay live. -/
noncomputable def IdleLocation.branch (C D : Set W) (j : IdleLocation (I := I) p)
    (K : Matrix (ZMod p) (ZMod p) ℂ) (f : W) :
    Matrix (WithWork R I p) (Input R I p) ℂ :=
  match j with
  | .waiting c spare i => waitingBranch p C D c (dataWaitOp p spare i K) f
  | .selection k =>
    FinalFactoryFault.swapBranchWithProgram p C D (k.run
      (ManyBody.placeAt (X := fun _ : ElementarySwap.Site I => ZMod p) k.wire K)) f

/-- Every location in this clock resolves to a single supported
gate replacement, with one cut that works for every final report. -/
theorem IdleLocation.resolve (C D : Set W) (j : IdleLocation (I := I) p)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : FinalFactoryFault.SwapCut (I := I) p, ∀ f : W,
      j.branch (R := R) p C D K f = FinalFactoryFault.branch p C D (.swap r) f := by
  cases j with
  | waiting c spare i => exact waitingBranch_resolve p C D c spare i K
  | selection j => exact FactoryClockedIdle.swapIdle_withReference p j K C D

/-- Giving an identity replacement at any declared tick recovers the
original fixed-report instrument, with unchanged physical outputs. -/
theorem IdleLocation.branch_one (C D : Set W) (j : IdleLocation (I := I) p) (f : W) :
    j.branch p C D 1 f = ElementaryReplacement.replacementBranch p R C D f := by
  cases j with
  | waiting c spare i =>
    dsimp only [IdleLocation.branch]
    rw [show dataWaitOp (R := R) p spare i 1 = 1 by
      rw [dataWaitOp, ManyBody.placeAt_one, FactoryProbes.lift, Matrix.one_kronecker_one,
        Matrix.submatrix_one_equiv]]
    exact waitingBranch_one p C D c f
  | selection j =>
    dsimp only [IdleLocation.branch]
    rw [ManyBody.placeAt_one, AddressedIdle.Slot.run_one, List.map_id,
      ← waitingBranch_one p C D HoldCut.scratch]
    rw [waitingBranch, heldColumns_one]
    rfl

/-- Compose the proved clock with the actual earlier native factory.
A unique report is still chosen only by the final flag instrument. -/
noncomputable def IdleLocation.factoryBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (j : IdleLocation (I := I) p)
    (K : Matrix (ZMod p) (ZMod p) ℂ) (f : W) :
    Matrix (PreparedFactory.TailOutput R I p) R ℂ :=
  j.branch p (zeroLabelCode α h₀ d) (reedSolomon α (2 * d + 1)) K f *
    (PreparedFactory.nativeBeforeTail p R α ha h₀ e 0).submatrix
      (PreparedFactory.tailLayout p).symm id

theorem IdleLocation.factoryBranch_one (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (j : IdleLocation (I := I) p) (f : W) :
    j.factoryBranch p α ha h₀ e 1 f = PreparedFactory.nativeFactoryBranch p R α ha h₀ e 0 f := by
  rw [IdleLocation.factoryBranch, IdleLocation.branch_one]
  rfl

/-- The normalized branch is an existing covered factory fault for all
reports at once. Thus the original selected-output contract applies. -/
theorem IdleLocation.factoryBranch_resolve (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (j : IdleLocation (I := I) p)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ r : FinalFactoryFault.SwapCut (I := I) p, ∀ f : W,
      j.factoryBranch (R := R) p α ha h₀ e K f =
        FinalFactoryFault.factoryBranch p α ha h₀ e (.swap r) f := by
  obtain ⟨r, hr⟩ := j.resolve (R := PreparedFactory.TailReference R I p) p (zeroLabelCode α h₀ d)
    (reedSolomon α (2 * d + 1)) K
  exact ⟨r, fun f => congrArg (fun M => M *
    (PreparedFactory.nativeBeforeTail p R α ha h₀ e 0).submatrix
      (PreparedFactory.tailLayout p).symm id) (hr f)⟩

/-- Insert a held data operator at a literal compiler arithmetic tick.
The two compiler slices act on the allocated bank and retain its
original probe. The scratch is still allocated only after both slices. -/
noncomputable def compilerDataColumns (C D : Set W) (t : FactoryCompilerClock.Tick p C D)
    (K : Matrix (LiveData R I p) (LiveData R I p) ℂ) :
    Matrix (WithWork R I p) (Input R I p) ℂ :=
  let carryProbe := fun B : Matrix (Bank I p) (Bank I p) ℂ =>
    (1 : Matrix (Probe I p) (Probe I p) ℂ) ⊗ₖ B
  let pre := carryProbe (FactoryCompilerClock.run p (t.before p C D)) *
    (HoldCut.workspace (I := I)).before p C D
  let post := (HoldCut.predicate (I := I)).after p C D *
    carryProbe (FactoryCompilerClock.run p (t.after p C D))
  ((post ⊗ₖ (1 : Matrix (LiveData R I p) (LiveData R I p) ℂ)) *
    ((1 : Matrix Compiler Compiler ℂ) ⊗ₖ K) *
    (pre ⊗ₖ (1 : Matrix (LiveData R I p) (LiveData R I p) ℂ))).submatrix
      (workLayout p) (Equiv.prodComm _ _)

theorem compilerDataColumns_eq (C D : Set W) (t : FactoryCompilerClock.Tick p C D)
    (K : Matrix (LiveData R I p) (LiveData R I p) ℂ) :
    compilerDataColumns p C D t K = heldColumns p C D HoldCut.workspace K := by
  dsimp only [compilerDataColumns]
  rw [HeldRegister.idle_at_cut, heldColumns_eq]
  apply congrArg (fun M => (M ⊗ₖ K).submatrix (workLayout p) (Equiv.prodComm _ _))
  rw [← (HoldCut.workspace (I := I)).compose p C D]
  simp only [HoldCut.after]
  let pre := FactoryCompilerClock.run p (t.before p C D)
  let post := FactoryCompilerClock.run p (t.after p C D)
  let attach := Matrix.basisInclusion (scratchAlloc (I := I) p)
  let A := (HoldCut.workspace (I := I)).before p C D
  let J : Matrix (Probe I p) (Probe I p) ℂ := 1
  have hid : (J ⊗ₖ post) * (J ⊗ₖ pre) = predicateOp p C D := by
    rw [← Matrix.mul_kronecker_mul, show J * J = J from Matrix.one_mul _,
      show post * pre = PairedReplacement.predicateBank p C D from t.ideal p C D]
    rfl
  change (attach * (J ⊗ₖ post)) * ((J ⊗ₖ pre) * A) =
    attach * predicateOp p C D * A
  rw [← Matrix.mul_assoc (attach * (J ⊗ₖ post)), Matrix.mul_assoc attach, hid]

/-- During the compiler the data words and the entire paired bank are
already live. In-bank idles carry a port exclusion witness. -/
inductive CompilerIdle (C D : Set W)
  | data (tick : FactoryCompilerClock.Tick p C D) (spare : Bool) (coordinate : I)
  | bank (slot : FactoryCompilerClock.Slot p C D)

/-- Run the actual final-tail instrument under a single declared
compiler-tick idle, with all copied words, work and reference retained. -/
noncomputable def CompilerIdle.branch (C D : Set W) (j : CompilerIdle p C D)
    (K : Matrix (ZMod p) (ZMod p) ℂ) (f : W) :
    Matrix (WithWork R I p) (Input R I p) ℂ :=
  match j with
  | .data t spare i => FinalFactoryFault.projectReport p f *
      (FinalFactoryFault.workOp p (eval (ElementarySwap.addressedSteps p (Fintype.univList I))) *
        compilerDataColumns p C D t (dataWaitOp p spare i K))
  | .bank s => FinalFactoryFault.predicateBranchWithProgram p (s.run p C D K) f

private theorem compilerData_branch_eq (C D : Set W) (t : FactoryCompilerClock.Tick p C D)
    (spare : Bool) (i : I) (K : Matrix (ZMod p) (ZMod p) ℂ) (f : W) :
    (CompilerIdle.data t spare i).branch (R := R) p C D K f =
      waitingBranch p C D HoldCut.workspace (dataWaitOp p spare i K) f := by
  dsimp only [CompilerIdle.branch, waitingBranch]
  rw [compilerDataColumns_eq]

/-- At an ideal idle the exact original report and output matrix are
recovered for every declared internal compiler slot. -/
theorem CompilerIdle.branch_one (C D : Set W) (j : CompilerIdle p C D) (f : W) :
    j.branch p C D 1 f = ElementaryReplacement.replacementBranch p R C D f := by
  cases j with
  | data t spare i =>
    rw [compilerData_branch_eq]
    exact (IdleLocation.waiting HoldCut.workspace spare i).branch_one p C D f
  | bank s =>
    dsimp only [CompilerIdle.branch]
    rw [s.run_one p C D, ← waitingBranch_one p C D HoldCut.workspace,
      waitingBranch, heldColumns_one]
    rfl

/-- Normalize each actual internal compiler idle to an existing
covered gate replacement, uniformly in the final reported flag word. -/
theorem CompilerIdle.resolve (C D : Set W) (j : CompilerIdle p C D)
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ fault : FinalFactoryFault.Fault p C D, ∀ f : W,
      j.branch (R := R) p C D K f = FinalFactoryFault.branch p C D fault f := by
  cases j with
  | data t spare i =>
    obtain ⟨r, hr⟩ := waitingBranch_resolve (R := R) p C D HoldCut.workspace spare i K
    exact ⟨.swap r, fun f => (compilerData_branch_eq p C D t spare i K f).trans (hr f)⟩
  | bank s =>
    obtain ⟨r, hr⟩ := s.resolve p C D K
    refine ⟨.predicate s.lane r, ?_⟩
    intro f
    dsimp only [CompilerIdle.branch]
    rw [hr, FinalFactoryFault.branch_predicate_eq_program]

/-- Run the earlier native stages, then the final-tail branch with the
specified internal compiler idle. No intermediate branch is normalized. -/
noncomputable def CompilerIdle.factoryBranch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (j : CompilerIdle p (zeroLabelCode α h₀ d : Set W) (reedSolomon α (2 * d + 1) : Set W))
    (K : Matrix (ZMod p) (ZMod p) ℂ) (f : W) : Matrix (PreparedFactory.TailOutput R I p) R ℂ :=
  j.branch p _ _ K f * (PreparedFactory.nativeBeforeTail p R α ha h₀ e 0).submatrix
    (PreparedFactory.tailLayout p).symm id

/-- The normalized compiler idle is one covered fault of the full
native factory with its original final report and quantum outputs. -/
theorem CompilerIdle.factoryBranch_resolve (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I)
    (j : CompilerIdle p (zeroLabelCode α h₀ d : Set W) (reedSolomon α (2 * d + 1) : Set W))
    (K : Matrix (ZMod p) (ZMod p) ℂ) :
    ∃ fault : FinalFactoryFault.Fault p (zeroLabelCode α h₀ d : Set W)
      (reedSolomon α (2 * d + 1) : Set W),
      ∀ f : W, j.factoryBranch (R := R) p α ha h₀ e K f =
        FinalFactoryFault.factoryBranch p α ha h₀ e fault f := by
  obtain ⟨fault, hf⟩ := j.resolve (R := PreparedFactory.TailReference R I p) p _ _ K
  exact ⟨fault, fun f => congrArg (fun M =>
    M * (PreparedFactory.nativeBeforeTail p R α ha h₀ e 0).submatrix
      (PreparedFactory.tailLayout p).symm id) (hf f)⟩

end FTQCLean.AharonovBenOr.FactoryTailChronology
