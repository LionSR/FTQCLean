/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.WorkspaceInstrument

/-!
# Normalized mixed initialization of a native copy target

The inserted column acts on the actual resident dit before the first
touching SUM, not on a copy that already contains data. The proof
handles the arbitrary live source and the full retained raw register,
so it does not assume a classical or unentangled source.
-/

open Matrix
open scoped Kronecker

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
