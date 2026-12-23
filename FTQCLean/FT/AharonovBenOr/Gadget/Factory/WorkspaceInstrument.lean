/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.ScratchInstrument

/-!
# Native predicate workspace initialization

The initialized dit lives in one lane before any of that lane's
predicate gates. The allocated bank already holds the coherent copies.
Only the selected noncopy site is required to be blank. The full
predicate and selection programs follow the initialization, including
on raw branches without clean binary flags.
-/

open Matrix
open scoped Kronecker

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
