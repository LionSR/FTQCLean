/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.PreparedColumn
import FTQCLean.FT.AharonovBenOr.FactorySelectionInstrument

/-!
# A normalized fault at the actual swap-scratch initializer

The fault prepares a fresh dit, with potentially several environment
alternatives. Its effect after transport to the square grid is only
the blank projector. That projector fixes the real input to the
literal selection schedule, but not an arbitrary grid state.
-/

open Matrix Finset
open scoped Kronecker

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

/-- An isometric rotation after the recorded terminal keeps the instrument trace preserving. -/
theorem rotated_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {P : KrausFamily R Work} (hP : P.IsTP) :
    (followMatrix (terminal p P) (fourierWithReference p α ha h₀)).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one,
    followMatrix_effect _ (fourierWithReference_isometry p α ha h₀), terminal_effect]
  exact KrausFamily.isTP_iff_effect_eq_one.mp hP

/-- No new fault is assigned to the final rotation. The original
reported word retains its exact effect on the live input. -/
theorem rotated_reportEffect (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (P : KrausFamily R Work) (f : W) :
    reportEffect (followMatrix (terminal p P) (fourierWithReference p α ha h₀)) (report p P) f =
      reportEffect (terminal p P) (report p P) f := by
  apply reportEffect_of_gram (terminal p P) (fun j => fourierWithReference p α ha h₀ *
    (terminal p P).op j)
  intro j _
  rw [gram_mul, fourierWithReference_isometry, Matrix.mul_one]

/-- Each quantum column of the complementary output lies in the
advertised dit target error space. This is a support statement, not a
claim that its word is decoded by the earlier polynomial label map. -/
theorem rotated_slice_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (P : KrausFamily R Work)
    (hP : ∀ j a r, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ (2 * d)).toAddSubgroup)
      (fun x => (terminal p P).op j (x, r) a)) :
    ∀ j a r, SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
      (fun x => (followMatrix (terminal p P) (fourierWithReference p α ha h₀)).op j (x, r) a) := by
  intro j a r
  change SelectedSupport p _ (fun x =>
    (fourierWithReference (R := R) p α ha h₀ * (terminal p P).op j : Matrix (W × R) R ℂ) (x, r) a)
  rw [fourierWithReference_column]
  apply RecoveryComplementaryFactory.dit_rotate_support p hm α ha h₀
  exact hP j a r

/-- The complementary factory prepares the source of degree twice the
code degree, then applies the actual ideal Fourier rotation. -/
noncomputable abbrev ditInstrument (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin (2 * d) ↪ I) (i : I) (K : KrausFamily PUnit D) :
    KrausFamily R (W × R) :=
  followMatrix (terminal p (scratchPrefix p α ha h₀ e i K)) (fourierWithReference p α ha h₀)

theorem ditInstrument_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin (2 * d) ↪ I) (i : I) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (ditInstrument (R := R) p α ha h₀ e i K).IsTP :=
  rotated_isTP p α ha h₀ (scratchPrefix_isTP p α ha h₀ e i hK)

/-- No new fault is assigned to the final rotation. The original
reported word retains its exact effect on the live input. -/
theorem ditInstrument_reportEffect (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin (2 * d) ↪ I) (i : I) (K : KrausFamily PUnit D) (f : W) :
    let P := scratchPrefix (R := R) p α ha h₀ e i K
    reportEffect (ditInstrument p α ha h₀ e i K) (report p P) f =
      reportEffect (terminal p P) (report p P) f :=
  rotated_reportEffect p α ha h₀ _ f

/-- Each quantum column of the complementary output lies in the
advertised dit target error space. This is a support statement, not a
claim that its word is decoded by the earlier polynomial label map. -/
theorem ditInstrument_slice_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (e : Fin (2 * d) ↪ I) (i : I) (K : KrausFamily PUnit D) :
    let T := ditInstrument (R := R) p α ha h₀ e i K
    ∀ j a r, SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
      (fun x => T.op j (x, r) a) :=
  rotated_slice_support p α ha h₀ hm _ (scratch_slice_support p α ha h₀ e (by omega) i K)

end DitTarget

end FTQCLean.AharonovBenOr.FactoryScratchInstrument
