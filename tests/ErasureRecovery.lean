/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.ErasureRecovery
/-!
# Known-site reset and reference recovery

A two-site register carries a qubit and a known erased auxiliary qubit.
Reset followed by discard recovers its state jointly with a reference.
Selecting a branch before the reset can instead change the decoded state.
-/

open Matrix KrausFamily Register
open scoped ComplexOrder Kronecker

private def binarySites : Bool → Type := fun _ => Bool
private def erasedSite : Finset Bool := {true}

local instance : ∀ i, Fintype (binarySites i) := fun _ => inferInstanceAs (Fintype Bool)
local instance : ∀ i, DecidableEq (binarySites i) := fun _ => inferInstanceAs (DecidableEq Bool)

private abbrev Phys := ∀ i, binarySites i
private abbrev Good := Retained binarySites erasedSite
private abbrev Bad := Erased binarySites erasedSite

private def pad (b : Bool) : Bad := fun _ => b
private def cutBasis := erasureCut binarySites erasedSite

private def liftFresh : KrausFamily Good Phys :=
  ((single (1 : Matrix Good Good ℂ)).prod (prepare (pad false))).reindex
    (Equiv.prodUnique Good PUnit).symm cutBasis

private def forgetAux : KrausFamily Phys Good := discardSites binarySites erasedSite

private theorem liftFresh_map (τ : Matrix Good Good ℂ) :
    liftFresh.map τ =
      (τ ⊗ₖ Matrix.single (pad false) (pad false) 1).submatrix cutBasis cutBasis := by
  rw [liftFresh, map_reindex_eq]
  simp only [Equiv.symm_symm]
  have h : τ.submatrix (Equiv.prodUnique Good PUnit.{1}) (Equiv.prodUnique Good PUnit.{1}) =
      τ ⊗ₖ (1 : Matrix PUnit.{1} PUnit.{1} ℂ) := by
    ext ⟨a,u⟩ ⟨b,v⟩
    cases u
    cases v
    simp [kroneckerMap_apply]
  rw [h, KrausFamily.map_prod, KrausFamily.map_single, Matrix.one_mul,
    conjTranspose_one, Matrix.mul_one, map_prepare, Matrix.one_apply_eq, one_smul]

private theorem discard_liftFresh (τ : Matrix Good Good ℂ) :
    forgetAux.map (liftFresh.map τ) = τ := by
  rw [forgetAux, map_discardSites, liftFresh_map]
  change partialTraceRight
    (((τ ⊗ₖ Matrix.single (pad false) (pad false) 1).submatrix cutBasis cutBasis).submatrix
      cutBasis.symm cutBasis.symm) = _
  simp only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id,
    partialTraceRight_kronecker, trace_single_eq_same, one_smul]

private def bellKet (x : Good × Bool) : ℂ :=
  if (show Bool from x.1 ⟨false, by decide⟩) = x.2 then 1 else 0

private noncomputable def bellDensity : Matrix (Good × Bool) (Good × Bool) ℂ :=
  (1 / 2 : ℂ) • vecMulVec bellKet (star bellKet)

private instance : Unique {i // i ∉ erasedSite} where
  default := ⟨false, by decide⟩
  uniq i := by
    apply Subtype.ext
    rcases i with ⟨i, hi⟩
    cases i
    · rfl
    · exact (hi (by decide)).elim

private theorem half_nonnegative : (0 : ℂ) ≤ 1 / 2 := by
  have h := Complex.zero_le_real.mpr (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using h

example : bellDensity.PosSemidef ∧ bellDensity.trace = 1 := by
  constructor
  · exact (posSemidef_vecMulVec_self_star bellKet).smul half_nonnegative
  · let e : Good ≃ Bool := Equiv.funUnique _ _
    have hsum (g : Good) :
        (∑ b : Bool, bellKet (g,b) * star (bellKet (g,b))) = 1 := by
      cases h : (show Bool from g ⟨false, by decide⟩) <;>
        norm_num [bellKet, Fintype.sum_bool, h]
    rw [bellDensity, trace_smul, trace_vecMulVec, smul_eq_mul, dotProduct, Fintype.sum_prod_type]
    simp only [Pi.star_apply, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_congr e, Fintype.card_bool]
    norm_num

-- The actual channel overwrote the bad auxiliary with one. The complete recovery
-- still returns the whole Bell matrix, including its off-diagonal entries.
example :
    let ideal := (liftFresh.tensorRight Bool).map bellDensity
    let damaged := ((resetSites binarySites erasedSite (pad true)).tensorRight Bool).map ideal
    (forgetAux.tensorRight Bool).map
      (((resetSites binarySites erasedSite (pad false)).tensorRight Bool).map damaged) =
      bellDensity := by
  dsimp
  apply decode_resetSites_of_retainedMarginal binarySites erasedSite (pad false) liftFresh forgetAux
  · intro τ _ _
    unfold forgetAux
    rw [map_discardSites_resetSites]
    exact discard_liftFresh τ
  · exact retainedMarginal_map_onErasedSites binarySites erasedSite _
      (isTP_resetBasis (pad true)) _

-- A projection on the selected site's zero outcome is one Kraus operator.
private def postselectAuxZero : KrausFamily Phys Phys :=
  onErasedSites binarySites erasedSite (single (Matrix.single (pad false) (pad false) 1))

private def goodValue (b : Bool) : Good := fun _ => b

private def goodKet (b : Bool) : Matrix Good Good ℂ :=
  Matrix.single (goodValue b) (goodValue b) 1

private def auxKet (b : Bool) : Matrix Bad Bad ℂ :=
  Matrix.single (pad b) (pad b) 1

private noncomputable def correlatedInput : Matrix Phys Phys ℂ :=
  (((1 / 2 : ℂ) • (goodKet false ⊗ₖ auxKet false + goodKet true ⊗ₖ auxKet true))).submatrix
    cutBasis cutBasis

private theorem basisProjector_psd {A : Type} [DecidableEq A] (a : A) :
    (Matrix.single a a (1 : ℂ)).PosSemidef := by
  rw [← diagonal_single, posSemidef_diagonal_iff]
  intro i
  by_cases hi : i = a <;> simp [Pi.single, hi]

example : correlatedInput.PosSemidef ∧ correlatedInput.trace = 1 := by
  constructor
  · have h₀ := (basisProjector_psd (goodValue false)).kronecker (basisProjector_psd (pad false))
    have h₁ := (basisProjector_psd (goodValue true)).kronecker (basisProjector_psd (pad true))
    exact ((h₀.add h₁).smul half_nonnegative).submatrix cutBasis
  · rw [correlatedInput, trace_submatrix_equiv, trace_smul, trace_add,
      trace_kronecker, trace_kronecker]
    norm_num [goodKet, auxKet, trace_single_eq_same]

private theorem distinctPads : pad true ≠ pad false := by
  intro h
  have he := congrFun h (⟨true, by decide⟩ : {i // i ∈ erasedSite})
  change true = false at he
  cases he

private theorem postselect_map_good (x : Matrix Good Good ℂ) (b : Bool) :
    (postselectAuxZero.map ((x ⊗ₖ auxKet b).submatrix cutBasis cutBasis)) =
      if b then 0 else (x ⊗ₖ auxKet false).submatrix cutBasis cutBasis := by
  rw [postselectAuxZero, onErasedSites, map_reindex_eq]
  change
    (((single (1 : Matrix Good Good ℂ)).prod (single (auxKet false))).map
      (((x ⊗ₖ auxKet b).submatrix cutBasis cutBasis).submatrix cutBasis.symm cutBasis.symm)
    ).submatrix cutBasis cutBasis = _
  rw [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id, KrausFamily.map_prod,
    KrausFamily.map_single, KrausFamily.map_single, Matrix.one_mul, conjTranspose_one,
    Matrix.mul_one]
  cases b
  · simp [auxKet, conjTranspose_single, Matrix.single_mul_single_same]
  · have hz : auxKet false * auxKet true = 0 := by
      exact Matrix.single_mul_single_of_ne 1 _ _ _ distinctPads.symm 1
    simp [hz]

private theorem marginal_product (x : Matrix Good Good ℂ) (b : Bool) :
    forgetAux.map ((x ⊗ₖ auxKet b).submatrix cutBasis cutBasis) = x := by
  change (discardSites binarySites erasedSite).map _ = _
  rw [map_discardSites]
  change partialTraceRight (((x ⊗ₖ auxKet b).submatrix cutBasis cutBasis).submatrix
    cutBasis.symm cutBasis.symm) = _
  simp only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id,
    partialTraceRight_kronecker, auxKet, trace_single_eq_same, one_smul]

private theorem decoded_outputs :
    let reset := resetSites binarySites erasedSite (pad false)
    forgetAux.map (reset.map (postselectAuxZero.map correlatedInput)) =
      (1 / 2 : ℂ) • goodKet false ∧
    forgetAux.map (reset.map correlatedInput) =
      (1 / 2 : ℂ) • (goodKet false + goodKet true) := by
  simp only [forgetAux, map_discardSites_resetSites]
  change forgetAux.map (postselectAuxZero.map correlatedInput) = _ ∧
    forgetAux.map correlatedInput = _
  have h : correlatedInput = (1 / 2 : ℂ) •
      ((goodKet false ⊗ₖ auxKet false).submatrix cutBasis cutBasis +
        (goodKet true ⊗ₖ auxKet true).submatrix cutBasis cutBasis) := rfl
  rw [h]
  simp only [map_smul, map_add, postselect_map_good, Bool.false_eq_true, ite_false, ite_true,
    add_zero, marginal_product, and_self]

example : (postselectAuxZero.map correlatedInput).trace = 1 / 2 := by
  have hreset := isTP_resetSites binarySites erasedSite (pad false)
  have hforget := isTP_discardSites binarySites erasedSite
  have h := congrArg Matrix.trace decoded_outputs.1
  rw [forgetAux, trace_map hforget, trace_map hreset, trace_smul, goodKet,
    trace_single_eq_same, smul_eq_mul, mul_one] at h
  exact h

-- The two classical branches are perfectly correlated. Selecting zero and
-- resetting the site cannot restore the missing one branch, even after rescaling.
example (c : ℂ) :
    c • forgetAux.map ((resetSites binarySites erasedSite (pad false)).map
      (postselectAuxZero.map correlatedInput)) ≠
    forgetAux.map ((resetSites binarySites erasedSite (pad false)).map correlatedInput) := by
  rw [decoded_outputs.1, decoded_outputs.2]
  intro eq
  have hh := congrArg (fun M : Matrix Good Good ℂ => M (goodValue true) (goodValue true)) eq
  have ne : goodValue true ≠ goodValue false := by
    intro h
    have he := congrFun h (⟨false, by decide⟩ : {i // i ∉ erasedSite})
    change true = false at he
    cases he
  norm_num [goodKet, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply, ne.symm] at hh
