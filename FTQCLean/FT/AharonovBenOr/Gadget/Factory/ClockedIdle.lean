/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.CopyInitialization
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.BoundaryRecovery

/-!
# Clocked idle faults in the private copy and selection stages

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
