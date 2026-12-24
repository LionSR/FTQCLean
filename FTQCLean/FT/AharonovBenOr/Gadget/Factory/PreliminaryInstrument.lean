/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.WorkspaceInstruments

/-!
# Mixed preparation at the preliminary factory copy

An arbitrary Kraus preparation fills either one copy dit before the SUMs
or one blank workspace dit after the SUMs. The rest of the control circuit is retained on all flag
values, including those outside its fault-free image.
-/

open Matrix
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactoryPreliminaryInstrument

open PreparedFactory FactoryInstrumentBoundary FactoryDecodedInstrument
open FTQCLean.CircuitGram FTQCLean.RecordedKraus
open FactoryScratchInstrument (fourierWithReference fourierWithReference_isometry
  fourierWithReference_column)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "D" => ZMod p
local notation "Spect" => Spectators R I p
local notation "Live" => PrivateRejectionFlags.LiveData Spect I p
local notation "H" => Head R I p
local notation "Bank" => PrivateRejectionFlags.Bank I p
local notation "Raw" => PrivateRejectionFlags.Raw I p
local notation "Pre" => WithPreBank R I p
local notation "TRef" => TailReference R I p
local notation "In" => TailInput R I p
local notation "Work" => TailOutput R I p

local instance : Fintype H := inferInstance
local instance : Fintype Live := inferInstance
local instance : Fintype Pre := inferInstance
local instance : Fintype TRef := inferInstance
local instance : Fintype In := inferInstance
local instance : Fintype Work := inferInstance
local instance : DecidableEq W := inferInstance
local instance : DecidableEq Spect := inferInstance
local instance : DecidableEq Live := inferInstance
local instance : DecidableEq H := inferInstance
local instance : DecidableEq Pre := inferInstance
local instance : DecidableEq TRef := inferInstance
local instance : DecidableEq In := inferInstance
local instance : DecidableEq Work := FinalFactoryFault.finalDecEqWork p

/-- The untouched resource words and reference are copied through by
identity. Only the resident copy dit is prepared by the supplied map. -/
noncomputable abbrev rawFamily (v : I × I) (K : KrausFamily PUnit D) :
    KrausFamily H (H × Raw) :=
  reindexOutput (withLeftIdentity Live
    (FactoryCopyInstrument.copied p (PrivateRejectionFlags.visits I) v K))
    (Equiv.prodAssoc Live W Raw)

theorem rawFamily_isTP (v : I × I) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (rawFamily (R := R) p v K).IsTP :=
  reindexOutput_isTP
    (withLeftIdentity_isTP Live (FactoryCopyInstrument.copied_isTP p _ v hK)) _

omit [Fintype R] in
theorem rawFamily_op (v : I × I) (K : KrausFamily PUnit D) (t : K.Index) :
    let cut := FactoryInitialization.preliminaryCopyInitialization p v
      (fun a => K.op t a PUnit.unit)
    (rawFamily (R := R) p v K).op t =
      PrivateRejectionFlags.replacementColumns p Live cut.before cut.after cut.replacement := by
  dsimp only
  ext y x
  change (1 : Matrix Live Live ℂ) y.1.1 x.1 *
    (FactoryCopyInstrument.copied p (PrivateRejectionFlags.visits I) v K).op t
      (y.1.2, y.2) x.2 = _
  rw [FactoryCopyInstrument.copied_op]
  exact FactoryInitialization.preliminaryCopyInitialization_withReference p v _ y x

omit [Fintype R] in
theorem rawFamily_zero_op (v : I × I) (t : (KrausFamily.prepare (0 : D)).Index) :
    (rawFamily (R := R) p v (KrausFamily.prepare 0)).op t =
      PrivateRejectionFlags.copyColumns p Live := by
  ext y x
  change (1 : Matrix Live Live ℂ) y.1.1 x.1 *
    (FactoryCopyInstrument.copied p (PrivateRejectionFlags.visits I) v
      (KrausFamily.prepare 0)).op t (y.1.2, y.2) x.2 = _
  rw [FactoryCopyInstrument.copied_zero_op, PrivateRejectionFlags.copyColumns,
    Matrix.kronecker_apply]

theorem nativeHead_isometry (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) :
    (nativeHead p R α ha h₀ e 0)ᴴ * nativeHead p R α ha h₀ e 0 = 1 := by
  unfold nativeHead
  apply isometry_mul (rotate13_isometry p _)
  apply isometry_mul (sum34_isometry p)
  apply isometry_mul (sum12_isometry p)
  exact attachHead_zero_isometry p α ha h₀ e

/-- Keep the full preliminary bank until the original final report.
This part allocates only the clean predicate workspace. -/
noncomputable abbrev bankProgram (C : Set W) : Matrix (H × Bank) (H × Raw) ℂ :=
  ((1 : Matrix H H ℂ) ⊗ₖ PrivateRejectionFlags.predicateBank p C) *
    Matrix.basisInclusion (PrivateRejectionFlags.allocateBank p)

theorem predicateBank_isometry (C : Set W) :
    (PrivateRejectionFlags.predicateBank p C)ᴴ * PrivateRejectionFlags.predicateBank p C = 1 := by
  unfold PrivateRejectionFlags.predicateBank
  exact Matrix.mem_unitaryGroup_iff'.mp (Matrix.piKronecker_mem_unitaryGroup fun _ =>
    AddressedFaultSupport.eval_unitary _)

theorem bankProgram_isometry (C : Set W) :
    (bankProgram (R := R) p C)ᴴ * bankProgram (R := R) p C = 1 := by
  dsimp only [bankProgram]
  apply isometry_mul _ (Matrix.basisInclusion_isIsometry
    (PrivateRejectionFlags.allocateBank (R := Live) p))
  have h : (1 : Matrix H H ℂ)ᴴ * 1 = 1 := by
    rw [Matrix.conjTranspose_one, Matrix.one_mul]
  exact isometry_tensor h (predicateBank_isometry p C)

noncomputable abbrev control (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) : Matrix Pre (H × Bank) ℂ :=
  undoFirst p (polynomialFourierWeights p α ha h₀) *
    PrivateRejectionFlags.nativeControl p Spect 1

theorem control_isometry (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) :
    (control (R := R) p α ha h₀)ᴴ * control p α ha h₀ = 1 := by
  dsimp only [control]
  apply isometry_mul (undoFirst_isometry p _)
  rw [PrivateRejectionFlags.nativeControl_eq]
  exact Matrix.mem_unitaryGroup_iff'.mp (Qudit.permMatrix_mem_unitaryGroup _)

/-- Finish from the completed preliminary bank, leaving the output
unmeasured. This also serves a fault placed in the bank itself. -/
noncomputable abbrev finish (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (d : ℕ) (F : KrausFamily R (H × Bank)) : KrausFamily R Work :=
  followMatrix (reindexOutput (followMatrix F (control p α ha h₀)) (tailLayout p).symm)
    (ElementaryReplacement.prepareAndReplace p TRef (zeroLabelCode α h₀ d)
      (reedSolomon α (Fintype.card I - d)))

theorem finish_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (d : ℕ) {F : KrausFamily R (H × Bank)} (hF : F.IsTP) : (finish p α ha h₀ d F).IsTP := by
  let U : Matrix Work In ℂ := ElementaryReplacement.prepareAndReplace p TRef
    (zeroLabelCode α h₀ d) (reedSolomon α (Fintype.card I - d))
  have h : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [ElementaryReplacement.prepareAndReplace_eq]
    exact @Matrix.basisInclusion_isIsometry Work In _
      (ElementaryReplacement.instDecidableEqWithWork p) _ _
  rw [KrausFamily.isTP_iff_effect_eq_one, followMatrix_effect _ h, reindexOutput_effect,
    followMatrix_effect _ (control_isometry p α ha h₀)]
  exact KrausFamily.isTP_iff_effect_eq_one.mp hF

theorem finish_branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (d : ℕ) (F : KrausFamily R (H × Bank)) (t : F.Index) (f : W) :
    FinalFactoryFault.projectReport (R := TRef) p f * (finish p α ha h₀ d F).op t =
      elementaryTail p (zeroLabelCode α h₀ d) (reedSolomon α (Fintype.card I - d)) f
        (control p α ha h₀ * F.op t) := by
  let U : Matrix Work In ℂ := ElementaryReplacement.prepareAndReplace p TRef
    (zeroLabelCode α h₀ d) (reedSolomon α (Fintype.card I - d))
  change _ * (U * ((control p α ha h₀ * F.op t : Matrix Pre R ℂ).submatrix
    (tailLayout p).symm id)) = _
  simp only [elementaryTail, ElementaryReplacement.replacementBranch,
    FinalFactoryFault.projectReport, U, Matrix.mul_assoc]

noncomputable abbrev copyBank (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (v : I × I)
    (K : KrausFamily PUnit D) : KrausFamily R (H × Bank) :=
  followMatrix (afterMatrix (rawFamily p v K) (nativeHead p R α ha h₀ e 0))
    (bankProgram p (zeroLabelCode α h₀ d))

noncomputable abbrev copyPrefix (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (v : I × I)
    (K : KrausFamily PUnit D) : KrausFamily R Work :=
  finish p α ha h₀ d (copyBank p α ha h₀ e v K)

theorem copyPrefix_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (v : I × I) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (copyPrefix (R := R) p α ha h₀ e v K).IsTP := by
  apply finish_isTP
  rw [KrausFamily.isTP_iff_effect_eq_one, followMatrix_effect _ (bankProgram_isometry p _)]
  exact KrausFamily.isTP_iff_effect_eq_one.mp
    (afterMatrix_isTP (rawFamily_isTP p v hK) (nativeHead_isometry p α ha h₀ e))

theorem copyBank_zero_op (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (v : I × I) (t : (KrausFamily.prepare (0 : D)).Index) :
    (copyBank p α ha h₀ e v (KrausFamily.prepare 0)).op t =
      PrivateRejectionFlags.prepare p Live (zeroLabelCode α h₀ d) * nativeHead p R α ha h₀ e 0 := by
  let A : Matrix (H × Bank) (H × Raw) ℂ := bankProgram p (zeroLabelCode α h₀ d)
  let X := nativeHead p R α ha h₀ e 0
  let expand (M : Matrix (H × Raw) H ℂ) : Matrix (H × Bank) R ℂ := A * (M * X)
  calc
    (copyBank p α ha h₀ e v (KrausFamily.prepare 0)).op t =
        expand ((rawFamily p v (KrausFamily.prepare 0)).op t) := rfl
    _ = expand (PrivateRejectionFlags.copyColumns p Live) :=
      congrArg expand (rawFamily_zero_op p v t)
    _ = _ := (Matrix.mul_assoc A (PrivateRejectionFlags.copyColumns p Live) X).symm

theorem control_prepared (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) :
    control p α ha h₀ *
      (PrivateRejectionFlags.prepare p Live (zeroLabelCode α h₀ d) * nativeHead p R α ha h₀ e 0) =
      nativeBeforeTail p R α ha h₀ e 0 := by
  let V := undoFirst (R := R) p (polynomialFourierWeights p α ha h₀)
  let A : Matrix Pre (H × Bank) ℂ := PrivateRejectionFlags.nativeControl p Spect 1
  let B : Matrix (H × Bank) H ℂ := PrivateRejectionFlags.prepare p Live (zeroLabelCode α h₀ d)
  let X := nativeHead p R α ha h₀ e 0
  change (V * A) * (B * X) = V * ((A * B) * X)
  rw [Matrix.mul_assoc V A (B * X), Matrix.mul_assoc A B X]

theorem copyPrefix_clean (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (v : I × I) (t : (KrausFamily.prepare (0 : D)).Index) :
    (copyPrefix p α ha h₀ e v (KrausFamily.prepare 0)).op t =
      RecoveryComplementaryFactory.cleanBeforeReadout (R := R) p α ha h₀ e := by
  let U : Matrix Work In ℂ := ElementaryReplacement.prepareAndReplace p TRef
    (zeroLabelCode α h₀ d) (reedSolomon α (Fintype.card I - d))
  let row : In ≃ Pre := (tailLayout p).symm
  change U * ((control p α ha h₀ * (copyBank p α ha h₀ e v (KrausFamily.prepare 0)).op t :
    Matrix Pre R ℂ).submatrix row id) = U * (nativeBeforeTail p R α ha h₀ e 0).submatrix row id
  rw [copyBank_zero_op, control_prepared]

theorem copyPrefix_branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (v : I × I) (K : KrausFamily PUnit D)
    (t : K.Index) (f : W) :
    FinalFactoryFault.projectReport (R := TRef) p f * (copyPrefix p α ha h₀ e v K).op t =
      RecoveryComplementaryEarly.Fault.branch p α ha h₀ e
        (.preliminaryCopy (FactoryInitialization.preliminaryCopyInitialization p v
          (fun a => K.op t a PUnit.unit))) f := by
  rw [finish_branch p α ha h₀ d (copyBank p α ha h₀ e v K) t f]
  unfold RecoveryComplementaryEarly.Fault.branch RecoveryComplementaryEarly.Fault.columns
  congr 1
  change control p α ha h₀ * (bankProgram p _ *
    ((rawFamily p v K).op t * nativeHead p R α ha h₀ e 0)) = _
  rw [rawFamily_op]
  simp only [control, bankProgram, beforeTailWithCopyFault,
    PrivateRejectionFlags.prepareCopyReplacement, Matrix.mul_assoc]

section Workspace

open FactoryInitialization (WorkspaceSite workspace_blank)

local notation "Lane" => PrivateRejectionFlags.Lane I p
local notation "S" => WorkspaceSite I p

/-- Locate the prepared dit inside one resident predicate lane, with
identity on the earlier coherent source and reference. -/
noncomputable def workspaceHom (lane : I) (s : S) :
    Matrix D D ℂ →+* Matrix (H × Bank) (H × Bank) ℂ :=
  (rightTensorHom H).comp ((addressedHom lane).comp (addressedHom s.val))

theorem workspaceHom_star (lane : I) (s : S) (E : Matrix D D ℂ) :
    workspaceHom (R := R) p lane s Eᴴ = (workspaceHom p lane s E)ᴴ := by
  simp only [workspaceHom, RingHom.comp_apply, addressedHom_star, rightTensorHom_star]

theorem blank_allocate (lane : I) (s : S) :
    workspaceHom (R := R) p lane s (blankProjector (0 : D)) *
      Matrix.basisInclusion (PrivateRejectionFlags.allocateBank p) =
      Matrix.basisInclusion (PrivateRejectionFlags.allocateBank p) := by
  apply fixes_basisInclusion
  intro y x
  let z := PrivateRejectionFlags.allocateBank (R := Live) p x
  have hz : z.2 lane s.val = 0 := workspace_blank p s (x.2 lane)
  let P := ManyBody.placeAt (X := fun _ : PrivateRejectionFlags.CompilerSite I p => D) s.val
    (blankProjector (0 : D))
  have he : P (y.2 lane) (z.2 lane) = (1 : Matrix Lane Lane ℂ) (y.2 lane) (z.2 lane) :=
    placeAt_blank_column s.val 0 _ _ hz
  change (workspaceHom p lane s (blankProjector (0 : D))) y z = _
  rw [← (workspaceHom (R := R) p lane s).map_one]
  change ((1 : Matrix H H ℂ) ⊗ₖ ManyBody.placeAt lane P) y z =
    ((1 : Matrix H H ℂ) ⊗ₖ ManyBody.placeAt (X := fun _ : I => Lane) lane
      (ManyBody.placeAt (X := fun _ : PrivateRejectionFlags.CompilerSite I p => D) s.val
        (1 : Matrix D D ℂ))) y z
  rw [ManyBody.placeAt_one (X := fun _ : PrivateRejectionFlags.CompilerSite I p => D),
    Matrix.kronecker_apply, Matrix.kronecker_apply, ManyBody.placeAt_apply,
    ManyBody.placeAt_apply, he]

/-- The predicate gates act after the inserted workspace preparation,
at precisely the cut used by the fixed-report single-location theorem. -/
theorem workspaceProgram_factor (C : Set W) (lane : I) (s : S) (a : D → ℂ) :
    let cut := FactoryInitialization.preliminaryWorkspaceInitialization p C s a
    onePredicateLane p C lane (predicateLocationMatrix p cut.before cut.after cut.replacement) =
      PrivateRejectionFlags.predicateBank p C * ManyBody.placeAt (X := fun _ : I => Lane) lane
        (FactoryInitialization.inputOp p s.val a) := by
  dsimp only
  rw [← FactoryInitialization.preliminaryWorkspaceInitialization_bank p C lane s a]
  unfold PrivateRejectionFlags.predicateBank
  rw [ManyBody.placeAt_eq_piKronecker, Matrix.piKronecker_mul]
  apply congrArg Matrix.piKronecker
  funext i
  by_cases h : i = lane
  · subst i
    rw [ite_eq_left rfl, Function.update_self]
  · rw [ite_eq_right h, Function.update_of_ne h, Matrix.mul_one]

noncomputable abbrev beforeWorkspace (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) : Matrix (H × Bank) R ℂ :=
  Matrix.basisInclusion (PrivateRejectionFlags.allocateBank p) *
    (PrivateRejectionFlags.copyColumns p Live * nativeHead p R α ha h₀ e 0)

theorem beforeWorkspace_isometry (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) :
    (beforeWorkspace (R := R) p α ha h₀ e)ᴴ * beforeWorkspace (R := R) p α ha h₀ e = 1 := by
  dsimp only [beforeWorkspace]
  apply isometry_mul (Matrix.basisInclusion_isIsometry
    (PrivateRejectionFlags.allocateBank (R := Live) p))
  apply isometry_mul _ (nativeHead_isometry p α ha h₀ e)
  rw [PrivateRejectionFlags.copyColumns_eq]
  exact Matrix.basisInclusion_isIsometry _

theorem blank_beforeWorkspace (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (lane : I) (s : S) :
    workspaceHom (R := R) p lane s (blankProjector (0 : D)) * beforeWorkspace p α ha h₀ e =
      beforeWorkspace p α ha h₀ e := by
  dsimp only [beforeWorkspace]
  rw [← Matrix.mul_assoc, blank_allocate]

noncomputable abbrev onWorkspace (lane : I) (s : S) (K : KrausFamily PUnit D) :
    KrausFamily (H × Bank) (H × Bank) :=
  placeFamily (workspaceHom p lane s) (blankFamily K 0)

theorem onWorkspace_op (lane : I) (s : S) (K : KrausFamily PUnit D) (t : K.Index) :
    (onWorkspace (R := R) p lane s K).op t =
      (1 : Matrix H H ℂ) ⊗ₖ ManyBody.placeAt (X := fun _ : I => Lane) lane
        (FactoryInitialization.inputOp p s.val (fun a => K.op t a PUnit.unit)) := by
  change (1 : Matrix H H ℂ) ⊗ₖ ManyBody.placeAt (X := fun _ : I => Lane) lane
      (ManyBody.placeAt (X := fun _ : PrivateRejectionFlags.CompilerSite I p => D) s.val
        ((blankFamily K 0).op t)) = _
  unfold FactoryInitialization.inputOp
  apply congrArg (fun M => (1 : Matrix H H ℂ) ⊗ₖ
    ManyBody.placeAt (X := fun _ : I => Lane) lane
      (ManyBody.placeAt (X := fun _ : PrivateRejectionFlags.CompilerSite I p => D) s.val M))
  ext x y
  exact blankFamily_entry K 0 t x y

noncomputable abbrev workspaceBank (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin d ↪ I) (lane : I) (s : S)
    (K : KrausFamily PUnit D) : KrausFamily R (H × Bank) :=
  followMatrix (afterMatrix (onWorkspace p lane s K) (beforeWorkspace p α ha h₀ e))
    ((1 : Matrix H H ℂ) ⊗ₖ PrivateRejectionFlags.predicateBank p (zeroLabelCode α h₀ d))

theorem workspaceBank_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (lane : I) (s : S) {K : KrausFamily PUnit D}
    (hK : K.IsTP) : (workspaceBank (R := R) p α ha h₀ e lane s K).IsTP := by
  have h : (1 : Matrix H H ℂ)ᴴ * 1 = 1 := by rw [Matrix.conjTranspose_one, Matrix.one_mul]
  have hU := predicateBank_isometry p (zeroLabelCode α h₀ d : Set W)
  rw [KrausFamily.isTP_iff_effect_eq_one, followMatrix_effect _ (isometry_tensor h hU)]
  apply KrausFamily.isTP_iff_effect_eq_one.mp
  apply afterMatrix_isTP_of_effect_fixes _ _ (beforeWorkspace_isometry p α ha h₀ e)
  rw [placeFamily_effect _ (workspaceHom_star p lane s), blankFamily_effect hK,
    blank_beforeWorkspace]

theorem workspaceBank_clean (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (lane : I) (s : S) (v : I × I)
    (t : (KrausFamily.prepare (0 : D)).Index) :
    (workspaceBank p α ha h₀ e lane s (KrausFamily.prepare 0)).op t =
      (copyBank (R := R) p α ha h₀ e v (KrausFamily.prepare 0)).op t := by
  change (_ : Matrix (H × Bank) (H × Bank) ℂ) *
    (workspaceHom p lane s ((blankFamily (KrausFamily.prepare 0) 0).op t) *
      beforeWorkspace p α ha h₀ e) =
    bankProgram p _ * ((rawFamily p v (KrausFamily.prepare 0)).op t * nativeHead p R α ha h₀ e 0)
  rw [blankFamily_prepare_op, blank_beforeWorkspace, rawFamily_zero_op]
  simp only [beforeWorkspace, bankProgram, Matrix.mul_assoc]

set_option maxHeartbeats 650000 in
-- The expanded preparation and bank factors require extra elaboration on RC2.
theorem workspacePrefix_branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (lane : I) (s : S) (K : KrausFamily PUnit D)
    (t : K.Index) (f : W) :
    FinalFactoryFault.projectReport (R := TRef) p f *
      (finish p α ha h₀ d (workspaceBank p α ha h₀ e lane s K)).op t =
      RecoveryComplementaryEarly.Fault.branch p α ha h₀ e (.preliminaryPredicate lane
        (FactoryInitialization.preliminaryWorkspaceInitialization p (zeroLabelCode α h₀ d)
          s (fun a => K.op t a PUnit.unit))) f := by
  let J : Matrix H H ℂ := 1
  let U : Matrix Bank Bank ℂ := PrivateRejectionFlags.predicateBank p (zeroLabelCode α h₀ d)
  let X : Matrix Bank Bank ℂ := ManyBody.placeAt (X := fun _ : I => Lane) lane
    (FactoryInitialization.inputOp p s.val (fun a => K.op t a PUnit.unit))
  let A : Matrix (H × Bank) R ℂ := beforeWorkspace p α ha h₀ e
  let cut := FactoryInitialization.preliminaryWorkspaceInitialization p (zeroLabelCode α h₀ d)
    s (fun a => K.op t a PUnit.unit)
  have hwork : (workspaceBank p α ha h₀ e lane s K).op t =
      (J ⊗ₖ U) * ((J ⊗ₖ X) * A) := by
    change (J ⊗ₖ U) * ((onWorkspace p lane s K).op t * A) = _
    rw [onWorkspace_op]
  have hloc : predicateLocationBeforeTail p α ha h₀ e lane cut =
      control p α ha h₀ * ((J ⊗ₖ (U * X)) * A) := by
    simp only [predicateLocationBeforeTail, prepareWithPredicateLane, cut, workspaceProgram_factor,
      control, J, U, X, A, beforeWorkspace, Matrix.mul_assoc]
  have hbank : (J ⊗ₖ U) * (J ⊗ₖ X) = J ⊗ₖ (U * X) := by
    rw [← Matrix.mul_kronecker_mul]
    simp [J]
  rw [finish_branch p α ha h₀ d (workspaceBank p α ha h₀ e lane s K) t f, hwork]
  change _ = elementaryTail p (zeroLabelCode α h₀ d) (reedSolomon α (Fintype.card I - d)) f
    (predicateLocationBeforeTail p α ha h₀ e lane cut)
  rw [hloc, ← hbank, Matrix.mul_assoc (J ⊗ₖ U) (J ⊗ₖ X) A]

end Workspace

/-- The native allocation sites in the preliminary private compiler. -/
inductive Location (I : Type) [Fintype I] (p : ℕ) [NeZero p] where
  | copy (lane source : I)
  | workspace (lane : I) (site : FactoryInitialization.WorkspaceSite I p)

/-- Retain the same environment alternatives before the final report
at either of the two genuine allocation stages. -/
noncomputable def birthOp (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Location I p) (K : KrausFamily PUnit D) (t : K.Index) :
    Matrix Work R ℂ :=
  match l with
  | .copy lane source => (copyPrefix p α ha h₀ e (lane, source) K).op t
  | .workspace lane s => (finish p α ha h₀ d (workspaceBank p α ha h₀ e lane s K)).op t

noncomputable abbrev birthPrefix (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Location I p) (K : KrausFamily PUnit D) :
    KrausFamily R Work :=
  ⟨K.Index, birthOp p α ha h₀ e l K⟩

theorem birthPrefix_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Location I p) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (birthPrefix (R := R) p α ha h₀ e l K).IsTP := by
  cases l with
  | copy lane source => exact copyPrefix_isTP p α ha h₀ e (lane, source) hK
  | workspace lane s => exact finish_isTP p α ha h₀ d (workspaceBank_isTP p α ha h₀ e lane s hK)

theorem birthPrefix_clean (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Location I p) (t : (KrausFamily.prepare (0 : D)).Index) :
    (birthPrefix p α ha h₀ e l (KrausFamily.prepare 0)).op t =
      RecoveryComplementaryFactory.cleanBeforeReadout (R := R) p α ha h₀ e := by
  cases l with
  | copy lane source => exact copyPrefix_clean p α ha h₀ e (lane, source) t
  | workspace lane s =>
    let K := KrausFamily.prepare (0 : D)
    let U : Matrix Work In ℂ := ElementaryReplacement.prepareAndReplace p TRef
      (zeroLabelCode α h₀ d) (reedSolomon α (Fintype.card I - d))
    change U * ((control p α ha h₀ * (workspaceBank p α ha h₀ e lane s K).op t :
      Matrix Pre R ℂ).submatrix (tailLayout p).symm id) = _
    rw [workspaceBank_clean p α ha h₀ e lane s (lane, lane)]
    exact copyPrefix_clean p α ha h₀ e (lane, lane) t

/-- Interpret each fixed environment alternative at its already
formalized native single-location replacement. -/
noncomputable def Location.fault (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Location I p) (a : D → ℂ) :
    RecoveryComplementaryEarly.Fault p α ha h₀ e :=
  match l with
  | .copy lane source => .preliminaryCopy
      (FactoryInitialization.preliminaryCopyInitialization p (lane, source) a)
  | .workspace lane s => .preliminaryPredicate lane
      (FactoryInitialization.preliminaryWorkspaceInitialization p (zeroLabelCode α h₀ d) s a)

theorem birthPrefix_branch (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (l : Location I p) (K : KrausFamily PUnit D)
    (t : K.Index) (f : W) :
    FinalFactoryFault.projectReport (R := TRef) p f * (birthPrefix p α ha h₀ e l K).op t =
      RecoveryComplementaryEarly.Fault.branch p α ha h₀ e
        (l.fault p α ha h₀ e (fun a => K.op t a PUnit.unit)) f := by
  cases l with
  | copy lane source => exact copyPrefix_branch p α ha h₀ e (lane, source) K t f
  | workspace lane s => exact workspacePrefix_branch p α ha h₀ e lane s K t f

theorem slice_support (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin d ↪ I) (hd : d < Fintype.card I) (l : Location I p)
    (K : KrausFamily PUnit D) :
    let T := terminal p (birthPrefix (R := R) p α ha h₀ e l K)
    ∀ j a r, SelectedSupport p (syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup)
      (fun x => T.op j (x, r) a) := by
  dsimp only
  apply terminal_slice_support p α h₀ d
  intro t ψ b
  rw [funext fun f => birthPrefix_branch p α ha h₀ e l K t f]
  exact RecoveryComplementaryEarly.Fault.support p α ha h₀ e hd
    (l.fault p α ha h₀ e (fun a => K.op t a PUnit.unit)) ψ b

theorem decoded_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (e : Fin d ↪ I)
    (l : Location I p) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (decode p α ha h₀ d (terminal p (birthPrefix (R := R) p α ha h₀ e l K))).IsTP :=
  (terminal_decoded_isTP_iff p α ha h₀ hm hd _
    (slice_support p α ha h₀ e (by omega) l K)).mpr (birthPrefix_isTP p α ha h₀ e l hK)

/-- No trace test or classical reference assumption is needed: the
phase decoder preserves the entire effect of each true report. -/
theorem phase_reportEffect (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (e : Fin d ↪ I)
    (l : Location I p) (K : KrausFamily PUnit D) (f : W) :
    let P := birthPrefix (R := R) p α ha h₀ e l K
    let T := terminal p P
    reportEffect (decode p α ha h₀ d T) (report p P) f = reportEffect T (report p P) f :=
  decode_reportEffect p α ha h₀ hm hd _ _ f fun j _ =>
    slice_support p α ha h₀ e (by omega) l K j

theorem report_trace (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (e : Fin d ↪ I)
    (l : Location I p) (K : KrausFamily PUnit D) (ρ : Matrix R R ℂ) (f : W) :
    let P := birthPrefix p α ha h₀ e l K
    let T := terminal p P
    (outcome (decode p α ha h₀ d T) (report p P) ρ f).trace =
      (outcome T (report p P) ρ f).trace := by
  dsimp only
  rw [trace_outcome_eq_trace_effect, trace_outcome_eq_trace_effect,
    phase_reportEffect p α ha h₀ hm hd e l K f]

theorem outcome_zero (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d) (e : Fin d ↪ I)
    (l : Location I p) (K : KrausFamily PUnit D) (ρ : Matrix R R ℂ) (f : W) :
    let P := birthPrefix p α ha h₀ e l K
    let Q := decode p α ha h₀ d (terminal p P)
    outcome Q (report p P) ρ f =
      Matrix.single 0 0 (1 : ℂ) ⊗ₖ outcome (restrictLabel Q 0) (report p P) ρ f := by
  apply FactoryDecodedInstrument.outcome_zero p α ha h₀ hm hd
  exact fun j _ => slice_support p α ha h₀ e (by omega) l K j

/-- The final weighted Fourier acts on the selected qudits only. The
environment and the complete original flag report remain available. -/
noncomputable abbrev ditInstrument (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin (2 * d) ↪ I) (l : Location I p) (K : KrausFamily PUnit D) :
    KrausFamily R (W × R) :=
  followMatrix (terminal p (birthPrefix p α ha h₀ e l K)) (fourierWithReference p α ha h₀)

theorem ditInstrument_isTP (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    {d : ℕ} (e : Fin (2 * d) ↪ I) (l : Location I p) {K : KrausFamily PUnit D} (hK : K.IsTP) :
    (ditInstrument (R := R) p α ha h₀ e l K).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, ditInstrument,
    followMatrix_effect _ (fourierWithReference_isometry p α ha h₀), terminal_effect]
  exact KrausFamily.isTP_iff_effect_eq_one.mp (birthPrefix_isTP p α ha h₀ e l hK)

theorem ditInstrument_reportEffect (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (e : Fin (2 * d) ↪ I) (l : Location I p)
    (K : KrausFamily PUnit D) (f : W) :
    let P := birthPrefix (R := R) p α ha h₀ e l K
    reportEffect (ditInstrument p α ha h₀ e l K) (report p P) f =
      reportEffect (terminal p P) (report p P) f := by
  dsimp only
  let P := birthPrefix (R := R) p α ha h₀ e l K
  apply reportEffect_of_gram (terminal p P) (fun j => fourierWithReference p α ha h₀ *
    (terminal p P).op j)
  intro j _
  rw [gram_mul, fourierWithReference_isometry, Matrix.mul_one]

theorem ditInstrument_slice_support (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {d : ℕ} (hm : Fintype.card I = 3 * d + 1)
    (e : Fin (2 * d) ↪ I) (l : Location I p) (K : KrausFamily PUnit D) :
    let T := ditInstrument (R := R) p α ha h₀ e l K
    ∀ j a r, SelectedSupport p (syndromeTarget (reedSolomon α (d + 1)).toAddSubgroup)
      (fun x => T.op j (x, r) a) := by
  dsimp only
  intro j a r
  let P := birthPrefix (R := R) p α ha h₀ e l K
  change SelectedSupport p _ (fun x =>
    (fourierWithReference (R := R) p α ha h₀ * (terminal p P).op j : Matrix (W × R) R ℂ) (x, r) a)
  rw [fourierWithReference_column]
  apply RecoveryComplementaryFactory.dit_rotate_support p hm α ha h₀
  exact slice_support p α ha h₀ e (by omega) l K j a r

end FTQCLean.AharonovBenOr.FactoryPreliminaryInstrument
