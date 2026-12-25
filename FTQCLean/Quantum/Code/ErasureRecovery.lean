/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.KrausMarginals
import FTQCLean.Quantum.Code.Erasure
import QICLean.Algebra.Kronecker.TensorMap

/-!
# Reference-stable recovery after resetting known erasures

A site reset throws away the old state on the selected sites and prepares
a fixed basis state there. Its error span has the fixed-set erasure
criterion. The complete reset channel is determined by the joint marginal
on the retained sites and the reference.
-/

open Matrix
open scoped ComplexOrder Kronecker

namespace KrausFamily

variable {A A' B B' R : Type}

theorem map_reindex_eq [Fintype A] [Fintype A'] (K : KrausFamily A B)
    (e : A' ≃ A) (f : B' ≃ B) (ρ : Matrix A' A' ℂ) :
    (K.reindex e f).map ρ = (K.map (ρ.submatrix e.symm e.symm)).submatrix f f := by
  ext x y
  simp only [map_apply, reindex_op, conjTranspose_submatrix, Matrix.sum_apply, submatrix_apply]
  congr 1
  funext i
  change K.Index at i
  have h : (ρ.submatrix e.symm e.symm).submatrix e e = ρ := by
    ext a b
    simp only [submatrix_apply, Equiv.symm_apply_apply]
  have eq :
      (K.op i).submatrix f e * ρ * ((K.op i)ᴴ).submatrix e f =
        (K.op i * ρ.submatrix e.symm e.symm * (K.op i)ᴴ).submatrix f f := by
    calc
      _ = (K.op i).submatrix f e * (ρ.submatrix e.symm e.symm).submatrix e e *
          ((K.op i)ᴴ).submatrix e f := by rw [h]
      _ = _ := by rw [submatrix_mul_equiv _ _ _ e, submatrix_mul_equiv _ _ _ e]
  exact congrArg (fun M : Matrix B' B' ℂ => M x y) eq

theorem map_tensorRight_eq [Fintype A] [Fintype R] [DecidableEq R] (K : KrausFamily A B) :
    (K.tensorRight R).map = tensorMapIdLM K.map := by
  apply Matrix.linearMap_ext_kronecker
  intro x y
  rw [tensorRight, map_prod, tensorMapIdLM_apply, tensorMapId_kronecker,
    KrausFamily.map_single, Matrix.one_mul, conjTranspose_one, Matrix.mul_one]

/-- Discard the old basis and prepare the chosen ket. Every input basis value
is summed over as a Kraus index. -/
def resetBasis [Fintype B] [DecidableEq B] (b₀ : B) : KrausFamily B B :=
  ⟨B, fun b => Matrix.single b₀ b 1⟩

theorem isTP_resetBasis [Fintype B] [DecidableEq B] (b₀ : B) : (resetBasis b₀).IsTP := by
  rw [isTP_iff_effect_eq_one, effect]
  simp only [resetBasis, conjTranspose_single, star_one, single_mul_single_same, mul_one]
  exact sum_single_one

theorem map_resetBasis [Fintype B] [DecidableEq B] (b₀ : B) (ρ : Matrix B B ℂ) :
    (resetBasis b₀).map ρ = ρ.trace • Matrix.single b₀ b₀ 1 := by
  ext b c
  by_cases hb : b = b₀ <;> by_cases hc : c = b₀ <;>
    simp [map_apply, resetBasis, trace, Matrix.sum_apply, Matrix.single_apply, hb, hc]

private noncomputable def appendBasis [DecidableEq B] (b₀ : B) :
    Matrix A A ℂ →ₗ[ℂ] Matrix (A × B) (A × B) ℂ where
  toFun σ := σ ⊗ₖ Matrix.single b₀ b₀ 1
  map_add' x y := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [kroneckerMap_apply, Matrix.add_apply, add_mul]
  map_smul' c x := by
    ext ⟨a,b⟩ ⟨d,e⟩
    simp only [kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]

/-- The entire output of the reset is the retained marginal tensored with the
fresh ket density matrix, even when the old right factor was entangled. -/
theorem map_prod_resetBasis [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (b₀ : B) (ρ : Matrix (A × B) (A × B) ℂ) :
    ((single (1 : Matrix A A ℂ)).prod (resetBasis b₀)).map ρ =
      partialTraceRight ρ ⊗ₖ Matrix.single b₀ b₀ 1 := by
  have h : ((single (1 : Matrix A A ℂ)).prod (resetBasis b₀)).map =
      appendBasis b₀ ∘ₗ partialTraceRightLM := by
    apply Matrix.linearMap_ext_kronecker
    intro x y
    change _ = (partialTraceRight (x ⊗ₖ y)) ⊗ₖ Matrix.single b₀ b₀ 1
    rw [map_prod, KrausFamily.map_single, Matrix.one_mul, conjTranspose_one, Matrix.mul_one,
      map_resetBasis, partialTraceRight_kronecker, kronecker_smul, smul_kronecker]
  exact LinearMap.congr_fun h ρ

end KrausFamily

namespace Register

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → Type)

abbrev Erased (S : Finset ι) := ∀ i : {i // i ∈ S}, X i
abbrev Retained (S : Finset ι) := ∀ i : {i // i ∉ S}, X i

/-- Put the retained sites first and the selected sites last. -/
def erasureCut (S : Finset ι) : (∀ i, X i) ≃ Retained X S × Erased X S :=
  (ManyBody.cutEquiv X S).trans (Equiv.prodComm _ _)

/-- Move only the erased sites past the reference, keeping all the other sites
and the reference in a single first factor. -/
def erasureCutRef (S : Finset ι) (R : Type) :
    ((∀ i, X i) × R) ≃ (Retained X S × R) × Erased X S :=
  ((erasureCut X S).prodCongr (Equiv.refl R)).trans
    ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
      (Equiv.prodAssoc _ _ _).symm))

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- A local Kraus family on the declared sites, with the complement untouched. -/
def onErasedSites (S : Finset ι) (K : KrausFamily (Erased X S) (Erased X S)) :
    KrausFamily (∀ i, X i) (∀ i, X i) :=
  ((KrausFamily.single (1 : Matrix (Retained X S) (Retained X S) ℂ)).prod K).reindex
    (erasureCut X S) (erasureCut X S)

/-- The actual Kraus family resetting the declared sites of the register. -/
def resetSites (S : Finset ι) (b₀ : Erased X S) : KrausFamily (∀ i, X i) (∀ i, X i) :=
  onErasedSites X S (KrausFamily.resetBasis b₀)

theorem isTP_resetSites (S : Finset ι) (b₀ : Erased X S) : (resetSites X S b₀).IsTP :=
  ((KrausFamily.isUnitary_single (one_mem _)).isTP.prod
    (KrausFamily.isTP_resetBasis b₀)).reindex _ _

theorem resetSites_op (S : Finset ι) (b₀ : Erased X S) (i : (resetSites X S b₀).Index) :
    (resetSites X S b₀).op i = ManyBody.place S (Matrix.single b₀ i.2 1) := by
  change Unit × Erased X S at i
  ext a b
  change
    (1 : Matrix (Retained X S) (Retained X S) ℂ) ((ManyBody.cutEquiv X S a).2)
        ((ManyBody.cutEquiv X S b).2) *
      Matrix.single b₀ i.2 (1 : ℂ) ((ManyBody.cutEquiv X S a).1) ((ManyBody.cutEquiv X S b).1) =
    Matrix.single b₀ i.2 (1 : ℂ) ((ManyBody.cutEquiv X S a).1) ((ManyBody.cutEquiv X S b).1) *
      (1 : Matrix (Retained X S) (Retained X S) ℂ) ((ManyBody.cutEquiv X S a).2)
        ((ManyBody.cutEquiv X S b).2)
  exact mul_comm _ _


theorem map_resetSites (S : Finset ι) (b₀ : Erased X S) (ρ : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    (resetSites X S b₀).map ρ =
      (partialTraceRight (ρ.submatrix (erasureCut X S).symm (erasureCut X S).symm) ⊗ₖ
        Matrix.single b₀ b₀ 1).submatrix (erasureCut X S) (erasureCut X S) := by
  rw [resetSites, onErasedSites, KrausFamily.map_reindex_eq, KrausFamily.map_prod_resetBasis]

/-- Discard the selected sites, with output basis given by the complement. -/
def discardSites (S : Finset ι) : KrausFamily (∀ i, X i) (Retained X S) :=
  (KrausFamily.traceRight (Retained X S) (Erased X S)).reindex (erasureCut X S) (Equiv.refl _)

theorem isTP_discardSites (S : Finset ι) : (discardSites X S).IsTP :=
  (KrausFamily.isTP_traceRight (β := Retained X S) (F := Erased X S)).reindex _ _

theorem map_discardSites (S : Finset ι) (ρ : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    (discardSites X S).map ρ =
      partialTraceRight (ρ.submatrix (erasureCut X S).symm (erasureCut X S).symm) := by
  rw [discardSites, KrausFamily.map_reindex_eq, KrausFamily.map_traceRight]
  rfl

/-- Discarding the selected sites makes an earlier reset of those sites redundant. -/
theorem map_discardSites_resetSites (S : Finset ι) (b₀ : Erased X S)
    (ρ : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    (discardSites X S).map ((resetSites X S b₀).map ρ) = (discardSites X S).map ρ := by
  rw [map_discardSites, map_resetSites, map_discardSites]
  simp only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id,
    partialTraceRight_kronecker, trace_single_eq_same, one_smul]

variable {R : Type}

/-- The joint marginal on the complement of the declared erasure set and the
reference. This keeps their correlations in one matrix. -/
noncomputable def retainedMarginal (S : Finset ι)
    (ρ : Matrix ((∀ i, X i) × R) ((∀ i, X i) × R) ℂ) :
    Matrix (Retained X S × R) (Retained X S × R) ℂ :=
  partialTraceRight (ρ.submatrix (erasureCutRef X S R).symm (erasureCutRef X S R).symm)

/-- Discard on the register and the identity on the reference realize the
retained/reference marginal. -/
theorem map_discardSites_ref [Fintype R] [DecidableEq R] (S : Finset ι)
    (ρ : Matrix ((∀ i, X i) × R) ((∀ i, X i) × R) ℂ) :
    ((discardSites X S).tensorRight R).map ρ = retainedMarginal X S ρ := by
  rw [KrausFamily.map_tensorRight_eq]
  ext ⟨a,r⟩ ⟨b,s⟩
  rw [tensorMapIdLM_apply, tensorMapId_apply, map_discardSites]
  rfl

/-- Extend the physical site reset by the identity on an arbitrary reference. -/
theorem map_resetSites_ref [Fintype R] [DecidableEq R] (S : Finset ι) (b₀ : Erased X S)
    (ρ : Matrix ((∀ i, X i) × R) ((∀ i, X i) × R) ℂ) :
    ((resetSites X S b₀).tensorRight R).map ρ =
      (retainedMarginal X S ρ ⊗ₖ Matrix.single b₀ b₀ 1).submatrix
        (erasureCutRef X S R) (erasureCutRef X S R) := by
  rw [KrausFamily.map_tensorRight_eq]
  ext ⟨a,r⟩ ⟨b,s⟩
  rw [tensorMapIdLM_apply, tensorMapId_apply, map_resetSites]
  rfl

/-- A complete local channel on the erased sites preserves the retained/reference
marginal, even if an individual selected Kraus branch changes it. -/
theorem retainedMarginal_map_onErasedSites [Fintype R] [DecidableEq R] (S : Finset ι)
    (K : KrausFamily (Erased X S) (Erased X S)) (hK : K.IsTP)
    (ρ : Matrix ((∀ i, X i) × R) ((∀ i, X i) × R) ℂ) :
    retainedMarginal X S (((onErasedSites X S K).tensorRight R).map ρ) =
      retainedMarginal X S ρ := by
  ext ⟨a,r⟩ ⟨b,s⟩
  let e := erasureCut X S
  have h := KrausFamily.partialTraceRight_map_prod
    (KrausFamily.single (1 : Matrix (Retained X S) (Retained X S) ℂ)) K hK
    ((bipartiteSlice ρ r s).submatrix e.symm e.symm)
  rw [KrausFamily.map_single, Matrix.one_mul, conjTranspose_one, Matrix.mul_one] at h
  have hslice :
      (bipartiteSlice (((onErasedSites X S K).tensorRight R).map ρ) r s).submatrix
          e.symm e.symm =
        ((KrausFamily.single (1 : Matrix (Retained X S) (Retained X S) ℂ)).prod K).map
          ((bipartiteSlice ρ r s).submatrix e.symm e.symm) := by
    rw [KrausFamily.map_tensorRight_eq, tensorMapIdLM_apply]
    change (((onErasedSites X S K).map (bipartiteSlice ρ r s)).submatrix e.symm e.symm) = _
    rw [onErasedSites, KrausFamily.map_reindex_eq]
    ext x y
    simp only [e, submatrix_apply, Equiv.apply_symm_apply]
  rw [← hslice] at h
  exact congrArg (fun M : Matrix (Retained X S) (Retained X S) ℂ => M a b) h

/-- Any downstream recovery receives the same full state after resetting the
erased sites of inputs with the same retained/reference marginal. -/
theorem resetSites_eq_of_retainedMarginal [Fintype R] [DecidableEq R]
    (S : Finset ι) (b₀ : Erased X S)
    {ρ σ : Matrix ((∀ i, X i) × R) ((∀ i, X i) × R) ℂ}
    (h : retainedMarginal X S ρ = retainedMarginal X S σ) :
    ((resetSites X S b₀).tensorRight R).map ρ =
      ((resetSites X S b₀).tensorRight R).map σ := by
  rw [map_resetSites_ref, map_resetSites_ref, h]

end Register

namespace QCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- The supported reset channel and flagged erasure have the same
Knill–Laflamme condition at the declared set of sites. -/
theorem corrects_resetSites_iff {Q : QCode (∀ i, X i)} {S : Finset ι}
    (b₀ : Register.Erased X S) :
    Q.Corrects (Set.range (Register.resetSites X S b₀).op) ↔
      Q.Corrects (Set.range (erasureOp (X := X) S)) := by
  rw [corrects_erasureOp_iff]
  have prod (a b : Register.Erased X S) :
      ((Register.resetSites X S b₀).op ((), a))ᴴ * (Register.resetSites X S b₀).op ((), b) =
        ManyBody.place S (Matrix.single a b 1) := by
    have ha : (Register.resetSites X S b₀).op ((), a) = ManyBody.place S (Matrix.single b₀ a 1) :=
      Register.resetSites_op X S b₀ ((), a)
    have hb : (Register.resetSites X S b₀).op ((), b) = ManyBody.place S (Matrix.single b₀ b 1) :=
      Register.resetSites_op X S b₀ ((), b)
    rw [ha, hb, ← ManyBody.place_conjTranspose, ← ManyBody.place_mul,
      conjTranspose_single, star_one, single_mul_single_same, mul_one]
  constructor
  · intro h A hA
    refine IsSupportedOn.mem_of_place_single_mem (fun a b => ?_) hA
    rw [← prod a b]
    exact h _ ⟨_, rfl⟩ _ ⟨_, rfl⟩
  · rintro h _ ⟨⟨⟨⟩, a⟩, rfl⟩ _ ⟨⟨⟨⟩, b⟩, rfl⟩
    rw [prod a b]
    exact h (ManyBody.place_mem_supportedOperators _)

end QCode

open scoped MatrixOrder in
private theorem linearMap_eq_id_of_density {L : Type} [Fintype L]
    (F : Matrix L L ℂ →ₗ[ℂ] Matrix L L ℂ)
    (hF : ∀ τ, τ.PosSemidef → τ.trace = 1 → F τ = τ) : F = LinearMap.id := by
  classical
  have hspan : Submodule.span ℂ {τ : Matrix L L ℂ | τ.PosSemidef} = ⊤ := by
    simpa only [Matrix.nonneg_iff_posSemidef] using
      (CStarAlgebra.span_nonneg (A := Matrix L L ℂ))
  apply LinearMap.ext_on hspan
  intro τ hτ
  change τ.PosSemidef at hτ
  change F τ = τ
  by_cases ht : τ.trace = 0
  · rw [hτ.trace_eq_zero_iff.mp ht, map_zero]
  · obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp hτ.trace_nonneg
    have hc : (τ.trace.re : ℂ) = τ.trace := Complex.ext rfl hi
    have ht' : τ.trace.re ≠ 0 := fun h => ht (by rw [← hc, h, Complex.ofReal_zero])
    let c : ℂ := (τ.trace.re⁻¹ : ℝ)
    have hc₀ : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero ht')
    have hnorm : (c • τ).trace = 1 := by
      rw [trace_smul, smul_eq_mul, ← hc]
      dsimp [c]
      exact_mod_cast inv_mul_cancel₀ ht'
    have hpos : (c • τ).PosSemidef := by
      rw [show c • τ = τ.trace.re⁻¹ • τ by rw [Complex.coe_smul]]
      exact hτ.smul (inv_nonneg.mpr hr)
    have h := hF (c • τ) hpos hnorm
    rw [map_smul] at h
    simpa only [smul_smul, inv_mul_cancel₀ hc₀, one_smul] using congrArg (c⁻¹ • ·) h

namespace Register

variable {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → Type)
variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
variable {L R : Type} [Fintype L] [Fintype R] [DecidableEq R]

/-- For a supplied leading recovery that inverts the encoding after the
complete reset, a matching joint retained/reference marginal suffices to
recover the entire logical/reference state. Only reference-free exactness
on normalized logical density matrices is required from the supplied recovery. -/
theorem decode_resetSites_of_retainedMarginal (S : Finset ι) (b₀ : Erased X S)
    (E : KrausFamily L (∀ i, X i)) (D : KrausFamily (∀ i, X i) L)
    (hD : ∀ τ, τ.PosSemidef → τ.trace = 1 → D.map ((resetSites X S b₀).map (E.map τ)) = τ)
    (ρ : Matrix ((∀ i, X i) × R) ((∀ i, X i) × R) ℂ)
    (σ : Matrix (L × R) (L × R) ℂ)
    (hρ : retainedMarginal X S ρ = retainedMarginal X S ((E.tensorRight R).map σ)) :
    (D.tensorRight R).map (((resetSites X S b₀).tensorRight R).map ρ) = σ := by
  rw [resetSites_eq_of_retainedMarginal X S b₀ hρ,
    KrausFamily.map_tensorRight_eq, KrausFamily.map_tensorRight_eq, KrausFamily.map_tensorRight_eq]
  have h : D.map ∘ₗ (resetSites X S b₀).map ∘ₗ E.map = LinearMap.id :=
    linearMap_eq_id_of_density _ hD
  have href := LinearMap.congr_fun (congrArg (tensorMapIdLM (δ := R)) h) σ
  rw [tensorMapIdLM_comp, tensorMapIdLM_comp, tensorMapIdLM_id] at href
  exact href

end Register
