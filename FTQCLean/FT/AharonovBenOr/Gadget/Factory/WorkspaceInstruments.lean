/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ComplementaryCoverage
import FTQCLean.Circuit.PreparedColumn

/-!
# Faulty initialization of work registers

Normalized instruments for one fault in the initialization of the predicate workspace, the private
copies and the scratch register.
-/

section

open Matrix Finset
open scoped Kronecker

/-!
## An active replacement at the original selection gate

The prefix contains a clean allocated bank and scratch. After the
inserted fault, the suffix is the literal addressed swap program on
the actual, possibly nonbinary, flags.
-/

namespace FTQCLean.AharonovBenOr.FactorySelectionInstrument

open PreparedFactory FactoryDecodedInstrument FactoryInstrumentBoundary
open RecoveryComplementarySelectionWait (activeCut selection_gate_support)
open FactorySelectionCoverage (SelectionTick gates)
open FTQCLean.AddressedFaultSupport (eval eval_unitary)
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "TRef" => TailReference R I p
local notation "Work" => TailOutput R I p
local notation "Grid" => ElementarySwap.Basis I p
local notation "Sys" => fun _ : ElementarySwap.Site I => ZMod p
local notation "Bank" => PairedReplacement.Bank I p
local notation "Live" => PairedReplacement.Live TRef I p
local notation "Input" => PairedReplacement.Input TRef I p
local notation "Output" => PairedReplacement.Output TRef I p
local notation "Rest" => PairedReplacement.Spectator TRef I p

local instance : Fintype TRef := inferInstance
local instance : Fintype Live := inferInstance
local instance : Fintype Bank := inferInstance
local instance : Fintype Input := inferInstance
local instance : Fintype Output := inferInstance
local instance : Fintype Work := inferInstance
local instance : Fintype Rest := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq Live := inferInstance
local instance : DecidableEq Bank := inferInstance
local instance : DecidableEq Input := inferInstance
local instance : DecidableEq Output := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance : DecidableEq Rest := FinalFactoryFault.finalDecEqRest p

omit [Fintype R] in
theorem work_conjTranspose (M : Matrix Grid Grid ℂ) :
    (FinalFactoryFault.workOp (R := TRef) p M)ᴴ = FinalFactoryFault.workOp p Mᴴ := by
  simp only [FinalFactoryFault.workOp, FactoryProbes.lift_conjTranspose,
    Matrix.conjTranspose_submatrix]

/-- The actual grid embedding carries whole Kraus effects, not only
placed square unitaries. -/
noncomputable def workHom : Matrix Grid Grid ℂ →+* Matrix Work Work ℂ where
  toFun := FinalFactoryFault.workOp p
  map_zero' := by
    ext x y
    rw [FinalFactoryFault.workOp_apply]
    simp
  map_one' := by
    rw [FinalFactoryFault.workOp, Matrix.submatrix_one_equiv, FactoryProbes.lift_one]
  map_add' _ _ := by
    ext x y
    simp only [FinalFactoryFault.workOp_apply, Matrix.add_apply, add_mul]
  map_mul' := FinalFactoryFault.workOp_mul p

private noncomputable abbrev gridBefore (j : SelectionTick (I := I) p) : Matrix Grid Grid ℂ :=
  eval ((gates (I := I) p).take j.val)

private noncomputable abbrev gridAfter (j : SelectionTick (I := I) p) : Matrix Grid Grid ℂ :=
  eval ((gates (I := I) p).drop (j.val + 1))

/-- Before and after use the exact list split at the original active
position, even if neighboring gates carry identical labels. -/
noncomputable abbrev gridProgram (j : SelectionTick (I := I) p)
    (fault : KrausFamily Grid Grid) : KrausFamily Grid Grid :=
  ⟨fault.Index, fun i => gridAfter p j * fault.op i * gridBefore p j⟩

omit [Fintype R] [DecidableEq R] in
theorem gridProgram_isTP (j : SelectionTick (I := I) p) {fault : KrausFamily Grid Grid}
    (hF : fault.IsTP) : (gridProgram p j fault).IsTP := by
  have ha : (gridAfter p j)ᴴ * gridAfter p j = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (eval_unitary _)
  have hb : (gridBefore p j)ᴴ * gridBefore p j = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (eval_unitary _)
  let L : fault.Index → Matrix Grid Grid ℂ := fun i => gridAfter p j * fault.op i
  have hL : (replaceOps fault L).IsTP :=
    replaceOps_isTP fault L (fun i => by
      change (gridAfter p j * fault.op i)ᴴ * (gridAfter p j * fault.op i) = _
      rw [gram_mul, ha, mul_one]) hF
  change (afterMatrix (replaceOps fault L) (gridBefore p j)).IsTP
  exact afterMatrix_isTP hL hb

/-- Clean copy and predicate stages, and actual scratch attachment,
ending before the first active selection gate. -/
noncomputable abbrev beforeGrid (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) : Matrix Work R ℂ :=
  (Matrix.basisInclusion (ElementaryReplacement.appendScratch p) *
    PairedReplacement.prepare p TRef (zeroLabelCode α h₀ d)
      (reedSolomon α (Fintype.card I - d))) *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

theorem beforeGrid_isometry (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) :
    (beforeGrid (R := R) p α ha h₀ e)ᴴ * beforeGrid (R := R) p α ha h₀ e = 1 := by
  dsimp only [beforeGrid]
  apply isometry_mul
  · apply isometry_mul
    · exact Matrix.basisInclusion_isIsometry _
    · rw [PairedReplacement.prepare_eq]
      exact Matrix.basisInclusion_isIsometry _
  rw [gram_reindex_rows]
  exact beforeTail_isometry p α ha h₀ d (attachHead_zero_isometry p α ha h₀ e)

/-- Only the gate at the fixed original position is replaced. Every
alternative uses the physical unmeasured output, including scratch. -/
noncomputable abbrev selectionPrefix (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (j : SelectionTick (I := I) p)
    (fault : KrausFamily Grid Grid) : KrausFamily R Work :=
  afterMatrix (placeFamily (workHom p) (gridProgram p j fault)) (beforeGrid p α ha h₀ e)

theorem selectionPrefix_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (j : SelectionTick (I := I) p)
    {fault : KrausFamily Grid Grid} (hF : fault.IsTP) :
    (selectionPrefix (R := R) p α ha h₀ e j fault).IsTP :=
  afterMatrix_isTP (placeFamily_isTP _ (fun M => (work_conjTranspose (R := R) p M).symm)
    (gridProgram_isTP p j hF)) (beforeGrid_isometry p α ha h₀ e)

/-- The report projector is the original projector after the entire
literal faulty schedule, not a projector optimized for clean flags. -/
theorem selectionPrefix_branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (j : SelectionTick (I := I) p)
    (fault : KrausFamily Grid Grid) (i : fault.Index)
    (hK : fault.op i ∈ ManyBody.supportedOperators Sys (gates (I := I) p)[j.val].ports)
    (f : W) :
    FinalFactoryFault.projectReport (R := TRef) p f * (selectionPrefix p α ha h₀ e j fault).op i =
      FinalFactoryFault.branch p (zeroLabelCode α h₀ d) (reedSolomon α (Fintype.card I - d))
        (.swap (activeCut p j (fault.op i) hK)) f *
          (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id := by
  rw [FinalFactoryFault.branch_swap_eq_program, FinalFactoryFault.swapBranchWithProgram]
  let Q := FinalFactoryFault.projectReport (R := TRef) p f
  let V := FinalFactoryFault.workOp (R := TRef) p ((gridProgram p j fault).op i)
  let A : Matrix Work Output ℂ := Matrix.basisInclusion (ElementaryReplacement.appendScratch p)
  let B : Matrix Output Input ℂ := PairedReplacement.prepare p TRef (zeroLabelCode α h₀ d)
    (reedSolomon α (Fintype.card I - d))
  let H : Matrix Input R ℂ := (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id
  change Q * (V * ((A * B) * H)) = (Q * (V * (A * B))) * H
  simp only [Matrix.mul_assoc]

theorem slice_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (hk : d < Fintype.card I) (j : SelectionTick (I := I) p)
    (fault : KrausFamily Grid Grid)
    (hF : ∀ i, fault.op i ∈ ManyBody.supportedOperators Sys (gates (I := I) p)[j.val].ports) :
    let T := terminal p (selectionPrefix (R := R) p α ha h₀ e j fault)
    ∀ i a r, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => T.op i (x, r) a) := by
  dsimp only
  apply terminal_slice_support p α h₀ d
  intro i ψ b
  rw [funext fun f => selectionPrefix_branch p α ha h₀ e j fault i (hF i) f]
  exact (selection_gate_support p α ha h₀ e hk j (fault.op i) (hF i)).2 ψ b

/-- A complete local replacement at an actual selection gate yields a
complete decoded instrument. No renormalization on success appears. -/
theorem decoded_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (e : Fin d ↪ I)
    (j : SelectionTick (I := I) p) {fault : KrausFamily Grid Grid}
    (hF : fault.IsTP)
    (hloc : ∀ i, fault.op i ∈ ManyBody.supportedOperators Sys (gates (I := I) p)[j.val].ports) :
    let T := terminal p (selectionPrefix (R := R) p α ha h₀ e j fault)
    (decode p α ha h₀ d T).IsTP :=
  (terminal_decoded_isTP_iff p α ha h₀ hm hd _
    (slice_support p α ha h₀ e (by omega) j fault hloc)).mpr
      (selectionPrefix_isTP p α ha h₀ e j hF)

/-- The probability of each report comes from the actual faulty gate
schedule and is unchanged by the ideal label decoder. -/
theorem report_trace (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (e : Fin d ↪ I)
    (j : SelectionTick (I := I) p) (fault : KrausFamily Grid Grid)
    (hloc : ∀ i, fault.op i ∈ ManyBody.supportedOperators Sys (gates (I := I) p)[j.val].ports)
    (ρ : Matrix R R ℂ) (f : W) :
    let K := selectionPrefix p α ha h₀ e j fault
    let T := terminal p K
    (outcome (decode p α ha h₀ d T) (report p K) ρ f).trace =
      (outcome T (report p K) ρ f).trace :=
  decode_outcome_trace p α ha h₀ hm hd _ _ ρ f fun i _ =>
    slice_support p α ha h₀ e (by omega) j fault hloc i

/-- The selected word decodes to zero for each true report, with
unconditioned quantum syndrome and reference outputs. -/
theorem outcome_zero (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (e : Fin d ↪ I)
    (j : SelectionTick (I := I) p) (fault : KrausFamily Grid Grid)
    (hloc : ∀ i, fault.op i ∈ ManyBody.supportedOperators Sys (gates (I := I) p)[j.val].ports)
    (ρ : Matrix R R ℂ) (f : W) :
    let K := selectionPrefix p α ha h₀ e j fault
    let D := decode p α ha h₀ d (terminal p K)
    outcome D (report p K) ρ f =
      Matrix.single 0 0 (1 : ℂ) ⊗ₖ outcome (restrictLabel D 0) (report p K) ρ f := by
  apply FactoryDecodedInstrument.outcome_zero p α ha h₀ hm hd
  exact fun i _ => slice_support p α ha h₀ e (by omega) j fault hloc i

end FTQCLean.AharonovBenOr.FactorySelectionInstrument

/-!
## A normalized fault at the actual swap-scratch initializer

The fault prepares a fresh dit, with potentially several environment
alternatives. Its effect after transport to the square grid is only
the blank projector. That projector fixes the real input to the
literal selection schedule, but not an arbitrary grid state.
-/

namespace FTQCLean.AharonovBenOr.FactoryScratchInstrument

open PreparedFactory FactoryDecodedInstrument FactoryInstrumentBoundary
open FactorySelectionInstrument (workHom work_conjTranspose beforeGrid beforeGrid_isometry)
open FactoryTerminalClock (portRingHom portOp_star)
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "D" => ZMod p
local notation "TRef" => TailReference R I p
local notation "Work" => TailOutput R I p
local notation "Grid" => ElementarySwap.Basis I p
local notation "Site" => ElementarySwap.Site I
local notation "Sys" => fun _ : Site => D
local notation "In" => PairedReplacement.Input TRef I p
local notation "Out" => PairedReplacement.Output TRef I p
local notation "Rest" => PairedReplacement.Spectator TRef I p

local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype In := inferInstance
local instance : Fintype Out := inferInstance
local instance : Fintype Work := inferInstance
local instance : Fintype Rest := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq (PairedReplacement.Live TRef I p) := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq In := inferInstance
local instance : DecidableEq Out := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p
local instance : DecidableEq Rest := FinalFactoryFault.finalDecEqRest p

private theorem work_blank_column (i : I) (y x : Work) (hx : x.2 i = 0) :
    (portRingHom (R := R) p (i, none)) (blankProjector (0 : D)) y x =
      (1 : Matrix Work Work ℂ) y x := by
  let z := ElementarySwap.withScratch p (PairedReplacement.layout p x.1).2 x.2
  have hz : z (i, none) = 0 := hx
  have h (u : Grid) := placeAt_blank_column (i, none) 0 u z hz
  change FinalFactoryFault.workOp p (ManyBody.placeAt (X := Sys) (i, none)
    (blankProjector (0 : D))) y x = _
  rw [← (workHom (R := R) p).map_one]
  change _ = FinalFactoryFault.workOp p (1 : Matrix Grid Grid ℂ) y x
  rw [FinalFactoryFault.workOp_apply, FinalFactoryFault.workOp_apply]
  exact congrArg (fun v => v * (1 : Matrix Rest Rest ℂ)
    (PairedReplacement.layout p y.1).1 (PairedReplacement.layout p x.1).1) (h _)

private theorem blank_append (i : I) :
    (portRingHom (R := R) p (i, none)) (blankProjector (0 : D)) *
        Matrix.basisInclusion (ElementaryReplacement.appendScratch (R := TRef) p) =
      Matrix.basisInclusion (ElementaryReplacement.appendScratch (R := TRef) p) := by
  apply fixes_basisInclusion
  intro y x
  exact work_blank_column p i y _ (by rfl)

/-- The scratch projector fixes the actual native prefix on both
reference columns and all other live hardware coordinates. -/
theorem blank_beforeGrid (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (i : I) :
    (portRingHom (R := R) p (i, none)) (blankProjector (0 : D)) *
      beforeGrid p α ha h₀ e = beforeGrid p α ha h₀ e := by
  dsimp only [beforeGrid]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, blank_append]

/-- Square port representation of the true rectangular initialization
family; its only active input is the blank scratch coordinate. -/
noncomputable abbrev onScratch (i : I) (K : KrausFamily PUnit D) : KrausFamily Work Work :=
  placeFamily (portRingHom p (i, none)) (blankFamily K 0)

theorem onScratch_effect (i : I) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (onScratch (R := R) p i K).effect =
      (portRingHom p (i, none)) (blankProjector (0 : D)) := by
  rw [placeFamily_effect _ (fun M => (portOp_star (R := R) p (i, none) M).symm),
    blankFamily_effect hK]

theorem onScratch_op (i : I) (K : KrausFamily PUnit D) (t : K.Index) :
    (onScratch (R := R) p i K).op t =
      FinalFactoryFault.workOp p
        (FactoryInitialization.inputOp p (i, none) (fun x => K.op t x PUnit.unit)) := by
  change FinalFactoryFault.workOp p (ManyBody.placeAt (X := Sys) (i, none)
      ((blankFamily K 0).op t)) = _
  unfold FactoryInitialization.inputOp
  apply congrArg (fun M => FinalFactoryFault.workOp p (ManyBody.placeAt (X := Sys) (i, none) M))
  ext x y
  exact blankFamily_entry K 0 t x y

private noncomputable abbrev swapEvaluation : Matrix Grid Grid ℂ :=
  AddressedFaultSupport.eval (ElementarySwap.addressedSteps p (ElementaryReplacement.coordinates I))

private theorem selection_isometry :
    (FinalFactoryFault.workOp (R := TRef) p (swapEvaluation (I := I) p))ᴴ *
      FinalFactoryFault.workOp p (swapEvaluation p) = 1 := by
  have h : (swapEvaluation (I := I) p)ᴴ * swapEvaluation p = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (AddressedFaultSupport.eval_unitary _)
  rw [work_conjTranspose, ← FinalFactoryFault.workOp_mul, h]
  exact (workHom (R := R) (I := I) p).map_one

/-- Clean scratch allocation and full reversible selection are
isometric on every bank value, including nonbinary rejection flags. -/
theorem swapColumns_isometry :
    (ElementaryReplacement.swapColumns (I := I) p TRef)ᴴ *
      ElementaryReplacement.swapColumns (I := I) p TRef = 1 := by
  rw [FinalFactoryFault.swapColumns_factor]
  exact isometry_mul (selection_isometry (R := R) (I := I) p)
    (Matrix.basisInclusion_isIsometry _)

/-- The deterministic suffix runs on the actual initialized quantum
scratch value and acts on all flag values; no clean reduction is used. -/
noncomputable abbrev scratchPrefix (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (i : I) (K : KrausFamily PUnit D) : KrausFamily R Work :=
  followMatrix (afterMatrix (onScratch p i K) (beforeGrid p α ha h₀ e))
    (FinalFactoryFault.workOp p (swapEvaluation p))

/-- The full native prefix is complete, although its artificially
square single-port initialization representation is not. -/
theorem scratchPrefix_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (i : I) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (scratchPrefix (R := R) p α ha h₀ e i K).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, followMatrix_effect _ (selection_isometry p)]
  apply KrausFamily.isTP_iff_effect_eq_one.mp
  apply afterMatrix_isTP_of_effect_fixes _ _ (beforeGrid_isometry p α ha h₀ e)
  rw [onScratch_effect p i hK, blank_beforeGrid]

/-- The fault model specializes exactly to the already-defined clean
native matrix when the actual scratch initializer prepares zero. -/
theorem scratchPrefix_clean (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (i : I) (t : (KrausFamily.prepare (0 : D)).Index) :
    (scratchPrefix (R := R) p α ha h₀ e i (KrausFamily.prepare 0)).op t =
      RecoveryComplementaryFactory.cleanBeforeReadout p α ha h₀ e := by
  have h : (onScratch (R := R) p i (KrausFamily.prepare 0)).op t =
      (portRingHom p (i, none)) (blankProjector (0 : D)) :=
    congrArg (portRingHom p (i, none)) (blankFamily_prepare_op 0 t)
  change FinalFactoryFault.workOp p (swapEvaluation p) *
    ((onScratch p i (KrausFamily.prepare 0)).op t * beforeGrid p α ha h₀ e) = _
  rw [h, blank_beforeGrid, RecoveryComplementaryFactory.cleanBeforeReadout,
    ElementaryReplacement.prepareAndReplace, FinalFactoryFault.swapColumns_factor]
  simp only [beforeGrid, Matrix.mul_assoc]

/-- For each environment alternative and each true flag word this is
the precise branch of the original faulty scratch birth. -/
theorem scratchPrefix_branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (i : I) (K : KrausFamily PUnit D) (t : K.Index) (f : W) :
    FinalFactoryFault.projectReport (R := TRef) p f * (scratchPrefix p α ha h₀ e i K).op t =
      RecoveryComplementaryBirth.tailBranch p (zeroLabelCode α h₀ d)
        (reedSolomon α (Fintype.card I - d)) (.scratch i) (fun x => K.op t x PUnit.unit) f *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id := by
  have h := onScratch_op (R := R) p i K t
  change FinalFactoryFault.projectReport p f *
    (FinalFactoryFault.workOp p (swapEvaluation p) *
      ((onScratch p i K).op t * beforeGrid p α ha h₀ e)) = _
  rw [h, RecoveryComplementaryBirth.tailBranch, FinalFactoryFault.swapBranchWithProgram]
  rw [FinalFactoryFault.workOp_mul]
  let Q := FinalFactoryFault.projectReport (R := TRef) p f
  let U := FinalFactoryFault.workOp (R := TRef) p (swapEvaluation (I := I) p)
  let E := FinalFactoryFault.workOp (R := TRef) p
    (FactoryInitialization.inputOp p (i, none) (fun x => K.op t x PUnit.unit))
  let A : Matrix Work Out ℂ := Matrix.basisInclusion (ElementaryReplacement.appendScratch p)
  let B : Matrix Out In ℂ := PairedReplacement.prepare p TRef (zeroLabelCode α h₀ d)
    (reedSolomon α (Fintype.card I - d))
  let H : Matrix In R ℂ := (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id
  change Q * (U * (E * ((A * B) * H))) = (Q * ((U * E) * (A * B))) * H
  simp only [Matrix.mul_assoc]

theorem scratch_slice_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (hd : d < Fintype.card I) (i : I) (K : KrausFamily PUnit D) :
    let T := terminal p (scratchPrefix (R := R) p α ha h₀ e i K)
    ∀ j a r, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => T.op j (x, r) a) := by
  dsimp only
  apply terminal_slice_support p α h₀ d
  intro t ψ b
  rw [funext fun f => scratchPrefix_branch p α ha h₀ e i K t f]
  exact RecoveryComplementaryBirth.support p α ha h₀ e hd (.scratch i)
    (fun x => K.op t x PUnit.unit) ψ b

theorem scratch_decoded_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (e : Fin d ↪ I)
    (i : I) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (decode p α ha h₀ d (terminal p (scratchPrefix (R := R) p α ha h₀ e i K))).IsTP :=
  (terminal_decoded_isTP_iff p α ha h₀ hm hd _
    (scratch_slice_support p α ha h₀ e (by omega) i K)).mpr
      (scratchPrefix_isTP p α ha h₀ e i hK)

theorem scratch_report_trace (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (e : Fin d ↪ I)
    (i : I) (K : KrausFamily PUnit D) (ρ : Matrix R R ℂ) (f : W) :
    let P := scratchPrefix p α ha h₀ e i K
    let T := terminal p P
    (outcome (decode p α ha h₀ d T) (report p P) ρ f).trace =
      (outcome T (report p P) ρ f).trace :=
  decode_outcome_trace p α ha h₀ hm hd _ _ ρ f fun j _ =>
    scratch_slice_support p α ha h₀ e (by omega) i K j

theorem scratch_outcome_zero (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (e : Fin d ↪ I)
    (i : I) (K : KrausFamily PUnit D) (ρ : Matrix R R ℂ) (f : W) :
    let P := scratchPrefix p α ha h₀ e i K
    let Q := decode p α ha h₀ d (terminal p P)
    outcome Q (report p P) ρ f =
      Matrix.single 0 0 (1 : ℂ) ⊗ₖ outcome (restrictLabel Q 0) (report p P) ρ f := by
  apply FactoryDecodedInstrument.outcome_zero p α ha h₀ hm hd
  exact fun j _ => scratch_slice_support p α ha h₀ e (by omega) i K j

section DitTarget

/-- The physical weighted Fourier on selected data, with the reference held live. -/
noncomputable abbrev fourierWithReference (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) : Matrix (W × R) (W × R) ℂ :=
  (weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op ⊗ₖ (1 : Matrix R R ℂ)

theorem fourierWithReference_isometry (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) :
    (fourierWithReference (R := R) p α ha h₀)ᴴ * fourierWithReference p α ha h₀ = 1 := by
  have hR : (1 : Matrix R R ℂ)ᴴ * 1 = 1 := by
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
  exact isometry_tensor
    (Matrix.mem_unitaryGroup_iff'.mp
      (weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op_mem_unitaryGroup) hR

theorem fourierWithReference_column (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (M : Matrix (W × R) R ℂ) (r a : R) :
    (fun x => (fourierWithReference (R := R) p α ha h₀ * M : Matrix (W × R) R ℂ) (x, r) a) =
      (weightedFourierCircuit p (polynomialFourierWeights p α ha h₀)).op *ᵥ
        (fun x => M (x, r) a) := by
  funext x
  simp only [fourierWithReference, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.mulVec, dotProduct]

/-- The complementary factory prepares the source of degree twice the
code degree, then applies the actual ideal Fourier rotation. -/
noncomputable abbrev ditInstrument (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin (2 * d) ↪ I) (i : I) (K : KrausFamily PUnit D) :
    KrausFamily R (W × R) :=
  followMatrix (terminal p (scratchPrefix p α ha h₀ e i K)) (fourierWithReference p α ha h₀)

theorem ditInstrument_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin (2 * d) ↪ I) (i : I) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (ditInstrument (R := R) p α ha h₀ e i K).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, ditInstrument,
    followMatrix_effect _ (fourierWithReference_isometry p α ha h₀), terminal_effect]
  exact KrausFamily.isTP_iff_effect_eq_one.mp (scratchPrefix_isTP p α ha h₀ e i hK)

/-- No new fault is assigned to the final rotation. The original
reported word retains its exact effect on the live input. -/
theorem ditInstrument_reportEffect (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin (2 * d) ↪ I) (i : I) (K : KrausFamily PUnit D) (f : W) :
    let P := scratchPrefix (R := R) p α ha h₀ e i K
    reportEffect (ditInstrument p α ha h₀ e i K) (report p P) f =
      reportEffect (terminal p P) (report p P) f := by
  dsimp only
  let P := scratchPrefix (R := R) p α ha h₀ e i K
  let T := terminal p P
  let U := fourierWithReference (R := R) p α ha h₀
  apply reportEffect_of_gram T (fun j => U * T.op j)
  intro j _
  have hU : Uᴴ * U = 1 := fourierWithReference_isometry p α ha h₀
  rw [gram_mul, hU, Matrix.mul_one]

/-- Each quantum column of the complementary output lies in the
advertised dit target error space. This is a support statement, not a
claim that its word is decoded by the earlier polynomial label map. -/
theorem ditInstrument_slice_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (e : Fin (2 * d) ↪ I) (i : I) (K : KrausFamily PUnit D) :
    let T := ditInstrument (R := R) p α ha h₀ e i K
    ∀ j a r, SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
      (fun x => T.op j (x, r) a) := by
  dsimp only
  intro j a r
  let P := scratchPrefix (R := R) p α ha h₀ e i K
  change SelectedSupport p _ (fun x =>
    (fourierWithReference (R := R) p α ha h₀ * (terminal p P).op j : Matrix (W × R) R ℂ) (x, r) a)
  rw [fourierWithReference_column]
  apply RecoveryComplementaryFactory.dit_rotate_support p hm α ha h₀
  exact scratch_slice_support p α ha h₀ e (by omega) i K j a r

end DitTarget

end FTQCLean.AharonovBenOr.FactoryScratchInstrument

end

section

open Matrix
open scoped Kronecker

/-!
## Native predicate workspace initialization

The initialized dit lives in one lane before any of that lane's
predicate gates. The allocated bank already holds the coherent copies.
Only the selected noncopy site is required to be blank. The full
predicate and selection programs follow the initialization, including
on raw branches without clean binary flags.
-/

namespace FTQCLean.AharonovBenOr.FactoryWorkspaceInstrument

open PreparedFactory FactoryDecodedInstrument FactoryInstrumentBoundary
open FactoryInitialization (WorkspaceSite workspace_blank)
open FactoryScratchInstrument (swapColumns_isometry fourierWithReference
  fourierWithReference_isometry fourierWithReference_column)
open FTQCLean.CircuitGram FTQCLean.RecordedKraus

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "D" => ZMod p
local notation "TRef" => TailReference R I p
local notation "Work" => TailOutput R I p
local notation "L" => PairedReplacement.Lane I p
local notation "Bank" => PairedReplacement.Bank I p
local notation "In" => PairedReplacement.Input TRef I p
local notation "Out" => PairedReplacement.Output TRef I p
local notation "Raw" => I → PairedReplacement.Probe I p
local notation "S" => WorkspaceSite (Bool × I) p

local instance : Fintype TRef := inferInstance
local instance : Fintype (PairedReplacement.Live TRef I p) := inferInstance
local instance : Fintype Bank := inferInstance
local instance : Fintype In := inferInstance
local instance : Fintype Out := inferInstance
local instance : Fintype Work := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq (PairedReplacement.Live TRef I p) := inferInstance
local instance : DecidableEq Bank := inferInstance
local instance : DecidableEq In := inferInstance
local instance : DecidableEq Out := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

/-- The two actual addresses, private site and resident lane, followed by
the unchanged live input, give a star-preserving placement. -/
noncomputable def workspaceHom (lane : I) (s : S) :
    Matrix D D ℂ →+* Matrix Out Out ℂ :=
  (rightTensorHom In).comp ((addressedHom lane).comp (addressedHom s.val))

theorem workspaceHom_star (lane : I) (s : S) (E : Matrix D D ℂ) :
    workspaceHom (R := R) p lane s Eᴴ = (workspaceHom p lane s E)ᴴ := by
  simp only [workspaceHom, RingHom.comp_apply, addressedHom_star, rightTensorHom_star]

/-- The actual allocated columns fix the targeted workspace projector.
In particular this proof leaves every copied raw dit untouched. -/
theorem blank_allocate (lane : I) (s : S) :
    workspaceHom (R := R) p lane s (blankProjector (0 : D)) *
      Matrix.basisInclusion (PairedReplacement.allocateBank p) =
      Matrix.basisInclusion (PairedReplacement.allocateBank p) := by
  apply fixes_basisInclusion
  intro y x
  let z := PairedReplacement.allocateBank (R := TRef) p x
  have hz : z.2 lane s.val = 0 := workspace_blank p s (x.2 lane)
  let P := ManyBody.placeAt (X := fun _ : PairedReplacement.LaneSite I p => D) s.val
    (blankProjector (0 : D))
  have he : P (y.2 lane) (z.2 lane) = (1 : Matrix L L ℂ) (y.2 lane) (z.2 lane) :=
    placeAt_blank_column s.val 0 _ _ hz
  change (workspaceHom p lane s (blankProjector (0 : D))) y z = _
  rw [← (workspaceHom (R := R) p lane s).map_one]
  change ((1 : Matrix In In ℂ) ⊗ₖ ManyBody.placeAt lane P) y z =
    ((1 : Matrix In In ℂ) ⊗ₖ ManyBody.placeAt (X := fun _ : I => L) lane
      (ManyBody.placeAt (X := fun _ : PairedReplacement.LaneSite I p => D) s.val
        (1 : Matrix D D ℂ))) y z
  rw [ManyBody.placeAt_one (X := fun _ : PairedReplacement.LaneSite I p => D),
    Matrix.kronecker_apply, Matrix.kronecker_apply, ManyBody.placeAt_apply,
    ManyBody.placeAt_apply, he]

noncomputable abbrev bankIsometry (C D' : Set W) : Matrix Out Out ℂ :=
  (1 : Matrix In In ℂ) ⊗ₖ PairedReplacement.predicateBank p C D'

theorem bankIsometry_gram (C D' : Set W) :
    (bankIsometry (R := R) p C D')ᴴ * bankIsometry p C D' = 1 := by
  have h : (1 : Matrix In In ℂ)ᴴ * 1 = 1 := by rw [Matrix.conjTranspose_one, Matrix.one_mul]
  apply isometry_tensor h
  exact Matrix.mem_unitaryGroup_iff'.mp (Matrix.piKronecker_mem_unitaryGroup fun _ =>
    AddressedFaultSupport.eval_unitary _)

/-- Factor the literal faulted lane expression without commuting
the initialization through any of that lane's predicate gates. -/
theorem workspaceProgram_factor (C D' : Set W) (lane : I) (s : S) (a : D → ℂ) :
    RecoveryComplementaryBirth.workspaceProgram p C D' lane s a =
      PairedReplacement.predicateBank p C D' * ManyBody.placeAt (X := fun _ : I => L) lane
        (FactoryInitialization.inputOp p s.val a) := by
  unfold RecoveryComplementaryBirth.workspaceProgram PairedReplacement.predicateBank
  dsimp only
  rw [ManyBody.placeAt_eq_piKronecker, Matrix.piKronecker_mul]
  apply congrArg Matrix.piKronecker
  funext i
  by_cases h : i = lane
  · subst i
    rw [ite_eq_left rfl, Function.update_self]
  · rw [ite_eq_right h, Function.update_of_ne h, Matrix.mul_one]

noncomputable abbrev beforeWorkspace (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) : Matrix Out R ℂ :=
  Matrix.basisInclusion (PairedReplacement.allocateBank p) *
    (PairedReplacement.copyColumns p TRef *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id)

theorem beforeWorkspace_isometry (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) :
    (beforeWorkspace (R := R) p α ha h₀ e)ᴴ *
      beforeWorkspace (R := R) p α ha h₀ e = 1 := by
  dsimp only [beforeWorkspace]
  let q := PairedReplacement.allocateBank (R := TRef) (I := I) p
  apply isometry_mul (Matrix.basisInclusion_isIsometry q)
  apply isometry_mul
  · rw [PairedReplacement.copyColumns_eq]
    exact Matrix.basisInclusion_isIsometry _
  rw [gram_reindex_rows]
  exact beforeTail_isometry p α ha h₀ d (attachHead_zero_isometry p α ha h₀ e)

theorem blank_beforeWorkspace (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (lane : I) (s : S) :
    workspaceHom (R := R) p lane s (blankProjector (0 : D)) * beforeWorkspace p α ha h₀ e =
      beforeWorkspace p α ha h₀ e := by
  dsimp only [beforeWorkspace]
  rw [← Matrix.mul_assoc, blank_allocate]

noncomputable abbrev onWorkspace (lane : I) (s : S) (K : KrausFamily PUnit D) :
    KrausFamily Out Out :=
  placeFamily (workspaceHom p lane s) (blankFamily K 0)

theorem onWorkspace_effect (lane : I) (s : S) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (onWorkspace (R := R) p lane s K).effect = workspaceHom p lane s (blankProjector (0 : D)) := by
  rw [placeFamily_effect _ (fun M => workspaceHom_star (R := R) p lane s M),
    blankFamily_effect hK]

theorem onWorkspace_op (lane : I) (s : S) (K : KrausFamily PUnit D) (t : K.Index) :
    (onWorkspace (R := R) p lane s K).op t =
      (1 : Matrix In In ℂ) ⊗ₖ ManyBody.placeAt (X := fun _ : I => L) lane
        (FactoryInitialization.inputOp p s.val (fun a => K.op t a PUnit.unit)) := by
  change (1 : Matrix In In ℂ) ⊗ₖ ManyBody.placeAt (X := fun _ : I => L) lane
      (ManyBody.placeAt (X := fun _ : PairedReplacement.LaneSite I p => D) s.val
        ((blankFamily K 0).op t)) = _
  unfold FactoryInitialization.inputOp
  apply congrArg (fun M => (1 : Matrix In In ℂ) ⊗ₖ
    ManyBody.placeAt (X := fun _ : I => L) lane
      (ManyBody.placeAt (X := fun _ : PairedReplacement.LaneSite I p => D) s.val M))
  ext x y
  exact blankFamily_entry K 0 t x y

/-- Run the complete predicate and selection suffix on the actual bank
at the allocation, keeping separate mixed-initializer alternatives. -/
noncomputable abbrev workspacePrefix (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (lane : I) (s : S)
    (K : KrausFamily PUnit D) : KrausFamily R Work :=
  followMatrix (afterMatrix (onWorkspace p lane s K) (beforeWorkspace p α ha h₀ e))
    (ElementaryReplacement.swapColumns p TRef * bankIsometry p (zeroLabelCode α h₀ d)
      (reedSolomon α (Fintype.card I - d)))

theorem workspacePrefix_isTP (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (lane : I) (s : S)
    {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (workspacePrefix (R := R) p α ha h₀ e lane s K).IsTP := by
  have h := isometry_mul (swapColumns_isometry (R := R) (I := I) p)
    (bankIsometry_gram (R := R) p (zeroLabelCode α h₀ d) (reedSolomon α (Fintype.card I - d)))
  rw [KrausFamily.isTP_iff_effect_eq_one, followMatrix_effect _ h]
  apply KrausFamily.isTP_iff_effect_eq_one.mp
  apply afterMatrix_isTP_of_effect_fixes _ _ (beforeWorkspace_isometry p α ha h₀ e)
  rw [onWorkspace_effect p lane s hK, blank_beforeWorkspace]

theorem workspacePrefix_clean (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (lane : I) (s : S)
    (t : (KrausFamily.prepare (0 : D)).Index) :
    (workspacePrefix p α ha h₀ e lane s (KrausFamily.prepare 0)).op t =
      RecoveryComplementaryFactory.cleanBeforeReadout (R := R) p α ha h₀ e := by
  have h : (onWorkspace (R := R) p lane s (KrausFamily.prepare 0)).op t =
      workspaceHom p lane s (blankProjector (0 : D)) :=
    congrArg (workspaceHom p lane s) (blankFamily_prepare_op 0 t)
  change _ * ((onWorkspace p lane s (KrausFamily.prepare 0)).op t *
    beforeWorkspace p α ha h₀ e) = _
  rw [h, blank_beforeWorkspace, RecoveryComplementaryFactory.cleanBeforeReadout,
    ElementaryReplacement.prepareAndReplace, PairedReplacement.prepare]
  simp only [beforeWorkspace, bankIsometry, Matrix.mul_assoc]

/-- Exact equality at every physical report, before the reference or
any private workspace is discarded. -/
theorem workspacePrefix_branch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (lane : I) (s : S)
    (K : KrausFamily PUnit D) (t : K.Index) (f : W) :
    FinalFactoryFault.projectReport (R := TRef) p f *
        (workspacePrefix p α ha h₀ e lane s K).op t =
      RecoveryComplementaryBirth.tailBranch p (zeroLabelCode α h₀ d)
        (reedSolomon α (Fintype.card I - d)) (.finalWorkspace lane s)
        (fun a => K.op t a PUnit.unit) f *
      (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id := by
  let C : Set W := zeroLabelCode α h₀ d
  let D' : Set W := reedSolomon α (Fintype.card I - d)
  let U := PairedReplacement.predicateBank p C D'
  let X := ManyBody.placeAt (X := fun _ : I => L) lane
    (FactoryInitialization.inputOp p s.val (fun a => K.op t a PUnit.unit))
  let A : Matrix Out (In × Raw) ℂ := Matrix.basisInclusion (PairedReplacement.allocateBank p)
  let B : Matrix (In × Raw) In ℂ := PairedReplacement.copyColumns p TRef
  let H : Matrix In R ℂ := (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id
  let T := ElementaryReplacement.swapColumns (I := I) p TRef
  let Q := FinalFactoryFault.projectReport (R := TRef) p f
  let J : Matrix In In ℂ := 1
  change Q * ((T * (J ⊗ₖ U)) *
    ((onWorkspace p lane s K).op t * (A * (B * H)))) = _
  rw [onWorkspace_op, RecoveryComplementaryBirth.tailBranch, workspaceProgram_factor,
    ← FinalFactoryFault.predicateBranchWithColumns_bank,
    FinalFactoryFault.predicateBranchWithColumns]
  change Q * ((T * (J ⊗ₖ U)) * ((J ⊗ₖ X) * (A * (B * H)))) =
    (Q * (T * ((((J ⊗ₖ (U * X)) * A) * B)))) * H
  have h : (J ⊗ₖ U) * (J ⊗ₖ X) = J ⊗ₖ (U * X) := by
    rw [← Matrix.mul_kronecker_mul]
    simp [J]
  simp only [← Matrix.mul_assoc]
  rw [show ((Q * T) * (J ⊗ₖ U)) * (J ⊗ₖ X) = (Q * T) * (J ⊗ₖ (U * X)) by
    rw [Matrix.mul_assoc, h]]

theorem workspace_slice_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (hd : d < Fintype.card I)
    (lane : I) (s : S) (K : KrausFamily PUnit D) :
    let T := terminal p (workspacePrefix (R := R) p α ha h₀ e lane s K)
    ∀ j a r, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => T.op j (x, r) a) := by
  dsimp only
  apply terminal_slice_support p α h₀ d
  intro t ψ b
  rw [funext fun f => workspacePrefix_branch p α ha h₀ e lane s K t f]
  exact RecoveryComplementaryBirth.support p α ha h₀ e hd (.finalWorkspace lane s)
    (fun x => K.op t x PUnit.unit) ψ b

theorem workspace_decoded_isTP (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e : Fin d ↪ I) (lane : I) (s : S) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (decode p α ha h₀ d (terminal p (workspacePrefix (R := R) p α ha h₀ e lane s K))).IsTP :=
  (terminal_decoded_isTP_iff p α ha h₀ hm hd _
    (workspace_slice_support p α ha h₀ e (by omega) lane s K)).mpr
      (workspacePrefix_isTP p α ha h₀ e lane s hK)

theorem workspace_report_trace (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e : Fin d ↪ I) (lane : I) (s : S) (K : KrausFamily PUnit D) (ρ : Matrix R R ℂ) (f : W) :
    let P := workspacePrefix p α ha h₀ e lane s K
    let T := terminal p P
    (outcome (decode p α ha h₀ d T) (report p P) ρ f).trace =
      (outcome T (report p P) ρ f).trace :=
  decode_outcome_trace p α ha h₀ hm hd _ _ ρ f fun j _ =>
    workspace_slice_support p α ha h₀ e (by omega) lane s K j

theorem workspace_outcome_zero (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (e : Fin d ↪ I) (lane : I) (s : S) (K : KrausFamily PUnit D) (ρ : Matrix R R ℂ) (f : W) :
    let P := workspacePrefix p α ha h₀ e lane s K
    let Q := decode p α ha h₀ d (terminal p P)
    outcome Q (report p P) ρ f =
      Matrix.single 0 0 (1 : ℂ) ⊗ₖ outcome (restrictLabel Q 0) (report p P) ρ f := by
  apply FactoryDecodedInstrument.outcome_zero p α ha h₀ hm hd
  exact fun j _ => workspace_slice_support p α ha h₀ e (by omega) lane s K j

/-- The complementary source goes through the ideal weighted Fourier
gate after the real private predicate birth and recorded terminal. -/
noncomputable abbrev ditInstrument (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin (2 * d) ↪ I) (lane : I) (s : S)
    (K : KrausFamily PUnit D) : KrausFamily R (W × R) :=
  followMatrix (terminal p (workspacePrefix p α ha h₀ e lane s K)) (fourierWithReference p α ha h₀)

theorem ditInstrument_isTP (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin (2 * d) ↪ I) (lane : I) (s : S)
    {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (ditInstrument (R := R) p α ha h₀ e lane s K).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, ditInstrument,
    followMatrix_effect _ (fourierWithReference_isometry p α ha h₀), terminal_effect]
  exact KrausFamily.isTP_iff_effect_eq_one.mp (workspacePrefix_isTP p α ha h₀ e lane s hK)

theorem ditInstrument_reportEffect (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin (2 * d) ↪ I) (lane : I) (s : S)
    (K : KrausFamily PUnit D) (f : W) :
    let P := workspacePrefix (R := R) p α ha h₀ e lane s K
    reportEffect (ditInstrument p α ha h₀ e lane s K) (report p P) f =
      reportEffect (terminal p P) (report p P) f := by
  dsimp only
  let P := workspacePrefix (R := R) p α ha h₀ e lane s K
  apply reportEffect_of_gram (terminal p P) (fun j => fourierWithReference p α ha h₀ *
    (terminal p P).op j)
  intro j _
  rw [gram_mul, fourierWithReference_isometry, Matrix.mul_one]

theorem ditInstrument_slice_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (e : Fin (2 * d) ↪ I) (lane : I) (s : S) (K : KrausFamily PUnit D) :
    let T := ditInstrument (R := R) p α ha h₀ e lane s K
    ∀ j a r, SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
      (fun x => T.op j (x, r) a) := by
  dsimp only
  intro j a r
  let P := workspacePrefix (R := R) p α ha h₀ e lane s K
  change SelectedSupport p _ (fun x =>
    (fourierWithReference (R := R) p α ha h₀ * (terminal p P).op j : Matrix (W × R) R ℂ) (x, r) a)
  rw [fourierWithReference_column]
  apply RecoveryComplementaryFactory.dit_rotate_support p hm α ha h₀
  exact workspace_slice_support p α ha h₀ e (by omega) lane s K j a r

end FTQCLean.AharonovBenOr.FactoryWorkspaceInstrument

/-!
## Normalized mixed initialization of a native copy target

The inserted column acts on the actual resident dit before the first
touching SUM, not on a copy that already contains data. The proof
handles the arbitrary live source and the full retained raw register,
so it does not assume a classical or unentangled source.
-/

namespace FTQCLean.AharonovBenOr.FactoryCopyInstrument

open FTQCLean.CircuitGram FTQCLean.RecordedKraus
open RepeatedExtraction (wordBasis addressedExtraction)
open AddressedFaultSupport (eval eval_unitary)

section Extraction

variable {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]

variable (p : ℕ) [Fact p.Prime]

local notation "D" => ZMod p
local notation "W" => A → D
local notation "Raw" => J → W
local notation "Grid" => RepeatedExtraction.Basis A J p

omit [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] in
/-- The input includes arbitrary data and zero on every resident wire
before the copy list. This is a rectangular change of basis. -/
def inputEmbedding : W ↪ Grid where
  toFun x := (wordBasis (p := p)).symm (x, 0)
  inj' := fun _ _ h => congrArg Prod.fst ((wordBasis (p := p)).symm.injective h)

omit [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] in
theorem inputEmbedding_zero (v : J × A) (x : W) :
    inputEmbedding (J := J) p x (some v.1, v.2) = 0 := rfl

noncomputable abbrev atCopy (v : J × A) (K : KrausFamily PUnit D) : KrausFamily Grid Grid :=
  placeFamily (addressedHom (some v.1, v.2)) (blankFamily K 0)

theorem atCopy_op (v : J × A) (K : KrausFamily PUnit D) (t : K.Index) :
    (atCopy p v K).op t =
      FactoryInitialization.inputOp p (some v.1, v.2) (fun a => K.op t a PUnit.unit) := by
  unfold FactoryInitialization.inputOp
  change ManyBody.placeAt (X := fun _ : RepeatedExtraction.Site A J => D) (some v.1, v.2)
    ((blankFamily K 0).op t) = _
  apply congrArg (ManyBody.placeAt (X := fun _ : RepeatedExtraction.Site A J => D) (some v.1, v.2))
  ext x y
  exact blankFamily_entry K 0 t x y

theorem blank_inputEmbedding (v : J × A) :
    addressedHom (some v.1, v.2) (blankProjector (0 : D)) *
      Matrix.basisInclusion (inputEmbedding (A := A) (J := J) p) =
      Matrix.basisInclusion (inputEmbedding p) := by
  apply fixes_basisInclusion
  intro y x
  exact placeAt_blank_column (some v.1, v.2) 0 _ _ (inputEmbedding_zero p v x)

theorem atCopy_effect (v : J × A) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (atCopy p v K).effect = addressedHom (some v.1, v.2) (blankProjector (0 : D)) := by
  rw [placeFamily_effect _ (addressedHom_star _), blankFamily_effect hK]

/-- A normalized source-to-raw channel, for the actual addressed SUM
list and any finite preparation family on the chosen resident wire. -/
noncomputable abbrev copied (visits : List (J × A)) (v : J × A) (K : KrausFamily PUnit D) :
    KrausFamily W (W × Raw) :=
  reindexOutput
    (followMatrix (afterMatrix (atCopy p v K) (Matrix.basisInclusion (inputEmbedding p)))
      (eval (addressedExtraction visits)))
    (wordBasis (p := p)).symm

theorem copied_isTP (visits : List (J × A)) (v : J × A)
    {K : KrausFamily PUnit D} (hK : K.IsTP) : (copied p visits v K).IsTP := by
  have h := Matrix.mem_unitaryGroup_iff'.mp
    (eval_unitary (addressedExtraction (p := p) visits))
  rw [KrausFamily.isTP_iff_effect_eq_one, reindexOutput_effect, followMatrix_effect _ h]
  apply KrausFamily.isTP_iff_effect_eq_one.mp
  apply afterMatrix_isTP_of_effect_fixes _ _ (Matrix.basisInclusion_isIsometry (inputEmbedding p))
  rw [atCopy_effect p v hK, blank_inputEmbedding]

theorem copied_op (visits : List (J × A)) (v : J × A) (K : KrausFamily PUnit D) (t : K.Index) :
    (copied p visits v K).op t =
      FactoryInitialization.initializedCopyColumns p visits v (fun a => K.op t a PUnit.unit) := by
  ext y x
  change (eval (addressedExtraction visits) * ((atCopy p v K).op t *
    Matrix.basisInclusion (inputEmbedding p)) : Matrix Grid W ℂ)
      ((wordBasis (p := p)).symm y) x = _
  rw [← Matrix.mul_assoc, Matrix.mul_basisInclusion_apply, atCopy_op]; rfl

theorem copied_zero_op (visits : List (J × A)) (v : J × A)
    (t : (KrausFamily.prepare (0 : D)).Index) (y : W × Raw) (x : W) :
    (copied p visits v (KrausFamily.prepare 0)).op t y x =
      eval (addressedExtraction visits) ((wordBasis (p := p)).symm y)
        ((wordBasis (p := p)).symm (x, 0)) := by
  have h : (atCopy p v (KrausFamily.prepare 0)).op t =
      addressedHom (some v.1, v.2) (blankProjector (0 : D)) :=
    congrArg (addressedHom (some v.1, v.2)) (blankFamily_prepare_op 0 t)
  change (eval (addressedExtraction visits) * ((atCopy p v (KrausFamily.prepare 0)).op t *
    Matrix.basisInclusion (inputEmbedding p)) : Matrix Grid W ℂ)
      ((wordBasis (p := p)).symm y) x = _
  rw [h, blank_inputEmbedding, Matrix.mul_basisInclusion_apply]; rfl

end Extraction

section FinalTail

open PreparedFactory
open FactoryWorkspaceInstrument (bankIsometry bankIsometry_gram)
open FactoryScratchInstrument (swapColumns_isometry)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "D" => ZMod p
local notation "TRef" => TailReference R I p
local notation "Work" => TailOutput R I p
local notation "Live" => PairedReplacement.Live TRef I p
local notation "In" => PairedReplacement.Input TRef I p
local notation "Out" => PairedReplacement.Output TRef I p
local notation "Raw" => I → PairedReplacement.Probe I p
local notation "Visit" => I × (Bool × I)

local instance : Fintype TRef := inferInstance
local instance : Fintype Live := inferInstance
local instance : Fintype (PairedReplacement.Bank I p) := inferInstance
local instance : Fintype In := inferInstance
local instance : Fintype Out := inferInstance
local instance : Fintype Work := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq Live := inferInstance
local instance : DecidableEq (PairedReplacement.Bank I p) := inferInstance
local instance : DecidableEq In := inferInstance
local instance : DecidableEq Out := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

/-- Keep the earlier head and the live reference while inserting the
copy initialization before any of the paired extraction visits. -/
noncomputable abbrev rawFamily (v : Visit) (K : KrausFamily PUnit D) : KrausFamily In (In × Raw) :=
  reindexOutput (withLeftIdentity Live (copied p (PairedReplacement.visits I) v K))
    (Equiv.prodAssoc Live (PairedReplacement.Probe I p) Raw)

theorem rawFamily_isTP (v : Visit) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (rawFamily (R := R) p v K).IsTP :=
  reindexOutput_isTP (withLeftIdentity_isTP Live (copied_isTP p _ v hK)) _

omit [Fintype R] in
theorem rawFamily_op (v : Visit) (K : KrausFamily PUnit D) (t : K.Index) :
    (rawFamily (R := R) p v K).op t =
      RecoveryComplementaryBirth.rawColumns p v (fun a => K.op t a PUnit.unit) := by
  ext y x
  change (1 : Matrix Live Live ℂ) y.1.1 x.1 *
    (copied p (PairedReplacement.visits I) v K).op t (y.1.2, y.2) x.2 = _
  rw [copied_op]; rfl

omit [Fintype R] in
theorem rawFamily_zero_op (v : Visit) (t : (KrausFamily.prepare (0 : D)).Index) :
    (rawFamily (R := R) p v (KrausFamily.prepare 0)).op t =
      PairedReplacement.copyColumns p TRef := by
  ext y x
  change (1 : Matrix Live Live ℂ) y.1.1 x.1 *
      (copied p (PairedReplacement.visits I) v (KrausFamily.prepare 0)).op t (y.1.2, y.2) x.2 =
    PairedReplacement.copyColumns p TRef y x
  rw [copied_zero_op, PairedReplacement.copyColumns, Matrix.kronecker_apply]

noncomputable abbrev beforeCopies (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) : Matrix In R ℂ :=
  (nativeBeforeTail p R α ha h₀ e 0).submatrix (tailLayout p).symm id

theorem beforeCopies_isometry (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) :
    (beforeCopies (R := R) p α ha h₀ e)ᴴ * beforeCopies (R := R) p α ha h₀ e = 1 := by
  dsimp only [beforeCopies]
  rw [gram_reindex_rows]
  exact beforeTail_isometry p α ha h₀ d (attachHead_zero_isometry p α ha h₀ e)

/-- After the actual faulted copy list, allocate the clean predicate
workspace and execute the same reversible bank and selection as before. -/
noncomputable abbrev afterCopies (C D' : Set W) : Matrix Work (In × Raw) ℂ :=
  ElementaryReplacement.swapColumns p TRef *
    (bankIsometry p C D' * Matrix.basisInclusion (PairedReplacement.allocateBank p))

theorem afterCopies_isometry (C D' : Set W) :
    (afterCopies (R := R) p C D')ᴴ * afterCopies (R := R) p C D' = 1 := by
  dsimp only [afterCopies]
  apply isometry_mul (swapColumns_isometry (R := R) (I := I) p)
  apply isometry_mul (bankIsometry_gram (R := R) p C D')
  exact Matrix.basisInclusion_isIsometry _

noncomputable abbrev copyPrefix (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (v : Visit) (K : KrausFamily PUnit D) :
    KrausFamily R Work :=
  followMatrix (afterMatrix (rawFamily p v K) (beforeCopies p α ha h₀ e))
    (afterCopies p (zeroLabelCode α h₀ d) (reedSolomon α (Fintype.card I - d)))

theorem copyPrefix_isTP (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (v : Visit)
    {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (copyPrefix (R := R) p α ha h₀ e v K).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, followMatrix_effect _ (afterCopies_isometry p _ _)]
  exact KrausFamily.isTP_iff_effect_eq_one.mp
    (afterMatrix_isTP (rawFamily_isTP p v hK) (beforeCopies_isometry p α ha h₀ e))

theorem copyPrefix_clean (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (v : Visit)
    (t : (KrausFamily.prepare (0 : D)).Index) :
    (copyPrefix p α ha h₀ e v (KrausFamily.prepare 0)).op t =
      RecoveryComplementaryFactory.cleanBeforeReadout (R := R) p α ha h₀ e := by
  change _ * ((rawFamily p v (KrausFamily.prepare 0)).op t * beforeCopies p α ha h₀ e) = _
  rw [rawFamily_zero_op, RecoveryComplementaryFactory.cleanBeforeReadout,
    ElementaryReplacement.prepareAndReplace, PairedReplacement.prepare]
  simp only [beforeCopies, afterCopies, bankIsometry, Matrix.mul_assoc]

theorem copyPrefix_branch (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (v : Visit)
    (K : KrausFamily PUnit D) (t : K.Index) (f : W) :
    FinalFactoryFault.projectReport (R := TRef) p f * (copyPrefix p α ha h₀ e v K).op t =
      RecoveryComplementaryBirth.tailBranch p (zeroLabelCode α h₀ d)
        (reedSolomon α (Fintype.card I - d)) (.finalCopy v.1 v.2)
        (fun a => K.op t a PUnit.unit) f * beforeCopies p α ha h₀ e := by
  change _ * (_ * ((rawFamily p v K).op t * beforeCopies p α ha h₀ e)) = _
  rw [rawFamily_op, RecoveryComplementaryBirth.tailBranch, RecoveryComplementaryBirth.rawBranch]
  simp only [afterCopies, bankIsometry, Matrix.mul_assoc]

end FinalTail

end FTQCLean.AharonovBenOr.FactoryCopyInstrument

end
