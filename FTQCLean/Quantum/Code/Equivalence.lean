/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Distance
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Equivalent codes

Two codes on `n` sites with the same local basis type are equivalent when one is obtained from
the other by applying a unitary to each site and then permuting the sites. Equivalent codes
have the same dimension and the same distance.

Source: Gottesman, Definition 2.8 and Proposition 2.13 (p. 42).

## Main definitions

* `QCode.localUnitary U Q`: the image of the code `Q` under the product `⨂ i, U i` of
  single-site matrices.
* `QCode.permuteSites σ Q`: the image of the code `Q` under the permutation `σ` of the sites.
* `QCode.IsEquivalent Q Q'`: `Q'` is obtained from `Q` by single-site unitaries followed by a
  permutation of the sites.

## Main statements

* `QCode.IsEquivalent.refl`, `QCode.IsEquivalent.symm`, `QCode.IsEquivalent.trans`:
  equivalence of codes is an equivalence relation.
* `QCode.IsEquivalent.finrank_eq`, `QCode.IsEquivalent.distGE_iff`,
  `QCode.IsEquivalent.distance_eq`: Proposition 2.13.
* `QCode.distGE_map_iff`: an isometry that preserves the sizes of supports under conjugation
  preserves distance bounds.
-/

open Matrix
open scoped Kronecker

namespace QCode

section Transport

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An operator is detectable by the image of a code under an isometry `W` exactly when its
pullback `Wᴴ E W` is detectable by the code. -/
theorem mem_detectable_map_iff {Q : QCode n} {W : Matrix n n ℂ} (hW : Wᴴ * W = 1)
    {E : Matrix n n ℂ} : E ∈ detectable (Q.map W.mulVecLin) ↔ Wᴴ * E * W ∈ detectable Q := by
  have key : ∀ (c : ℂ) (ψ φ : n → ℂ), star ψ ⬝ᵥ ((Wᴴ * E * W) *ᵥ φ) = c * (star ψ ⬝ᵥ φ) ↔
      star (W *ᵥ ψ) ⬝ᵥ (E *ᵥ (W *ᵥ φ)) = c * (star (W *ᵥ ψ) ⬝ᵥ (W *ᵥ φ)) := fun c ψ φ ↦ by
    rw [star_dotProduct_conjTranspose_mul_mul_mulVec,
      star_mulVec_dotProduct_mulVec_of_isometry hW]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun ψ hψ φ hφ ↦ (key c ψ φ).mpr (hc _ ⟨ψ, hψ, rfl⟩ _ ⟨φ, hφ, rfl⟩)⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨φ, hφ, rfl⟩
    exact (key c ψ φ).mp (hc ψ hψ φ hφ)

/-- The image of a code under an isometry has the dimension of the code. -/
theorem finrank_map_of_isometry (Q : QCode n) {W : Matrix n n ℂ} (hW : Wᴴ * W = 1) :
    Module.finrank ℂ (Q.map W.mulVecLin) = Module.finrank ℂ Q :=
  (Submodule.equivMapOfInjective _ (mulVec_injective_of_isometry hW) Q).finrank_eq.symm

/-- Conjugating back after conjugating by an isometry gives the original operator. -/
theorem conjTranspose_mul_mul_mul_conjTranspose_mul {W : Matrix n n ℂ} (hW : Wᴴ * W = 1)
    (F : Matrix n n ℂ) : Wᴴ * (W * F * Wᴴ) * W = F := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.one_mul, Matrix.mul_assoc, hW,
    Matrix.mul_one]

/-- The matrix `P` with `P v = v ∘ e` for a bijection `e` of the basis is unitary:
`Pᴴ P = 1`. -/
theorem conjTranspose_submatrix_one_mul (e : n ≃ n) :
    ((1 : Matrix n n ℂ).submatrix e id)ᴴ * (1 : Matrix n n ℂ).submatrix e id = 1 := by
  ext x y
  simp [Matrix.mul_apply, Matrix.one_apply, ← Equiv.eq_symm_apply]

/-- The matrix `P` with `P v = v ∘ e` for a bijection `e` of the basis is unitary:
`P Pᴴ = 1`. -/
theorem submatrix_one_mul_conjTranspose (e : n ≃ n) :
    (1 : Matrix n n ℂ).submatrix e id * ((1 : Matrix n n ℂ).submatrix e id)ᴴ = 1 := by
  ext x y
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- Conjugating by the matrix `P` with `P v = v ∘ e` relabels the entries along `e⁻¹`. -/
theorem conjTranspose_submatrix_one_mul_mul (e : n ≃ n) (E : Matrix n n ℂ) :
    ((1 : Matrix n n ℂ).submatrix e id)ᴴ * E * (1 : Matrix n n ℂ).submatrix e id =
      E.submatrix e.symm e.symm := by
  ext x y
  simp [Matrix.mul_apply, Matrix.one_apply, ← Equiv.symm_apply_eq]
  simp [← Equiv.eq_symm_apply]

/-- Conjugating by the adjoint of the matrix `P` with `P v = v ∘ e` relabels the entries
along `e`. -/
theorem submatrix_one_mul_mul_conjTranspose (e : n ≃ n) (E : Matrix n n ℂ) :
    (1 : Matrix n n ℂ).submatrix e id * E * ((1 : Matrix n n ℂ).submatrix e id)ᴴ =
      E.submatrix e e := by
  ext x y
  simp [Matrix.mul_apply, Matrix.one_apply]

end Transport

section Register

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

/-- **Transport of distance.** Let `W` be an isometry such that conjugation by `W` and by
`Wᴴ` does not increase the size of supports. Then the image of a code under `W` has the same
distance bounds as the code. -/
theorem distGE_map_iff {Q : QCode (∀ i, X i)} {W : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hW : Wᴴ * W = 1)
    (h₁ : ∀ (S : Finset ι) (E : Matrix (∀ i, X i) (∀ i, X i) ℂ), E.IsSupportedOn S →
      ∃ T : Finset ι, T.card ≤ S.card ∧ (Wᴴ * E * W).IsSupportedOn T)
    (h₂ : ∀ (S : Finset ι) (E : Matrix (∀ i, X i) (∀ i, X i) ℂ), E.IsSupportedOn S →
      ∃ T : Finset ι, T.card ≤ S.card ∧ (W * E * Wᴴ).IsSupportedOn T) {d : ℕ} :
    DistGE (Q.map W.mulVecLin) d ↔ DistGE Q d := by
  constructor
  · intro h S hS F hF
    obtain ⟨T, hT, hWF⟩ := h₂ S F hF
    have := (mem_detectable_map_iff hW).mp (h T (hT.trans_lt hS) hWF)
    rwa [conjTranspose_mul_mul_mul_conjTranspose_mul hW] at this
  · intro h S hS E hE
    obtain ⟨T, hT, hWE⟩ := h₁ S E hE
    exact (mem_detectable_map_iff hW).mpr (h T (hT.trans_lt hS) hWE)

omit [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
/-- A product operator splits along the cut of the register at `S` as the Kronecker product
of its factors on `S` and its factors off `S`. -/
theorem piKron_eq_reindex_kronecker (S : Finset ι) (U : ∀ i, Matrix (X i) (X i) ℂ) :
    piKron U = reindex (Register.cut X S).symm (Register.cut X S).symm
      (piKron (fun i : {i // i ∈ S} ↦ U i) ⊗ₖ piKron (fun i : {i // i ∉ S} ↦ U i)) := by
  ext σ τ
  simp only [piKron_apply, reindex_apply, Equiv.symm_symm, submatrix_apply, kroneckerMap_apply,
    Register.cut_apply_fst, Register.cut_apply_snd]
  convert (Fintype.prod_subtype_mul_prod_subtype (· ∈ S) fun i ↦ U i (σ i) (τ i)).symm

/-- Conjugating `K ⊗ 1` by product operators whose factors are mutually inverse gives an
operator of the form `K' ⊗ 1` again. -/
theorem piKron_mul_placeOn_mul_piKron (S : Finset ι) {U V : ∀ i, Matrix (X i) (X i) ℂ}
    (hVU : ∀ i, V i * U i = 1)
    (K : Matrix (∀ i : {i // i ∈ S}, X i) (∀ i : {i // i ∈ S}, X i) ℂ) :
    piKron V * placeOn S K * piKron U =
      placeOn S
        (piKron (fun i : {i // i ∈ S} ↦ V i) * K * piKron fun i : {i // i ∈ S} ↦ U i) := by
  rw [piKron_eq_reindex_kronecker S V, piKron_eq_reindex_kronecker S U, placeOn, placeOn]
  simp only [reindex_apply, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one,
    piKron_mul, hVU, piKron_one]

/-- Conjugation by a product operator whose factors are mutually inverse preserves the
support of an operator. -/
theorem _root_.Matrix.IsSupportedOn.piKron_mul_mul_piKron {S : Finset ι}
    {E : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hE : E.IsSupportedOn S)
    {U V : ∀ i, Matrix (X i) (X i) ℂ} (hVU : ∀ i, V i * U i = 1) :
    (piKron V * E * piKron U).IsSupportedOn S := by
  obtain ⟨K, rfl⟩ := Matrix.isSupportedOn_iff_exists_placeOn.mp hE
  rw [piKron_mul_placeOn_mul_piKron S hVU]
  exact Matrix.isSupportedOn_placeOn S _

end Register

section Perm

variable {ι α : Type*}

/-- Relabelling the sites of an operator by a permutation `τ` moves its support `S` to the
image of `S` under `τ`. -/
theorem _root_.Matrix.IsSupportedOn.submatrix_comp_perm {S : Finset ι}
    {E : Matrix (ι → α) (ι → α) ℂ} (hE : E.IsSupportedOn S) (τ : Equiv.Perm ι) :
    (E.submatrix (fun x ↦ x ∘ τ) (fun x ↦ x ∘ τ)).IsSupportedOn (S.map τ.toEmbedding) := by
  have hmem : ∀ v, τ v ∈ S.map τ.toEmbedding ↔ v ∈ S := fun v ↦ by simp
  refine ⟨fun x y ⟨w, hw, hne⟩ ↦ hE.1 _ _ ⟨τ.symm w, ?_, by
    change x (τ (τ.symm w)) ≠ y (τ (τ.symm w))
    rwa [τ.apply_symm_apply]⟩,
    fun x y x' y' h1 h2 h3 h4 ↦ hE.2 _ _ _ _ (fun v hv ↦ h1 _ ((hmem v).mpr hv))
      (fun v hv ↦ h2 _ ((hmem v).mpr hv)) (fun v hv ↦ h3 _ (fun h ↦ hv ((hmem v).mp h)))
      (fun v hv ↦ h4 _ (fun h ↦ hv ((hmem v).mp h)))⟩
  rwa [← hmem, Equiv.apply_symm_apply]

/-- The bijection `x ↦ x ∘ σ` of the configurations induced by a permutation of the sites. -/
def sitePermEquiv (σ : Equiv.Perm ι) : (ι → α) ≃ (ι → α) :=
  σ.symm.arrowCongr (Equiv.refl α)

/-- The bijection induced by `σ` sends `x` to `x ∘ σ`. -/
@[simp]
theorem sitePermEquiv_apply (σ : Equiv.Perm ι) (x : ι → α) : sitePermEquiv σ x = x ∘ σ :=
  rfl

/-- The inverse of the bijection induced by `σ` sends `x` to `x ∘ σ⁻¹`. -/
@[simp]
theorem sitePermEquiv_symm_apply (σ : Equiv.Perm ι) (x : ι → α) :
    (sitePermEquiv σ).symm x = x ∘ σ.symm :=
  rfl

end Perm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α] [DecidableEq α]

/-- The image of the code `Q` under the product operator `⨂ i, U i`. -/
def localUnitary (U : ι → Matrix α α ℂ) (Q : QCode (ι → α)) : QCode (ι → α) :=
  Q.map (piKron U).mulVecLin

/-- The image of the code `Q` under the permutation `σ` of the sites: the state `ψ` is sent to
the state whose amplitude at a configuration `x` is the amplitude of `ψ` at `x ∘ σ`, so that
the tensor factor at site `i` moves to site `σ i`. -/
def permuteSites (σ : Equiv.Perm ι) (Q : QCode (ι → α)) : QCode (ι → α) :=
  Q.map (LinearMap.funLeft ℂ ℂ fun x : ι → α ↦ x ∘ σ)

/-- Two codes on the same sites with the same local basis type are equivalent when the second
is obtained from the first by a unitary on each site followed by a permutation of the sites
(Gottesman, Definition 2.8, p. 42, for any local dimension). -/
def IsEquivalent (Q Q' : QCode (ι → α)) : Prop :=
  ∃ (σ : Equiv.Perm ι) (U : ι → Matrix α α ℂ),
    (∀ i, U i ∈ Matrix.unitaryGroup α ℂ) ∧ Q' = permuteSites σ (localUnitary U Q)

/-- The permutation of the sites is the image under the matrix `P` with
`P v = v ∘ sitePermEquiv σ`. -/
theorem permuteSites_eq_map (σ : Equiv.Perm ι) (Q : QCode (ι → α)) :
    permuteSites σ Q =
      Q.map ((1 : Matrix (ι → α) (ι → α) ℂ).submatrix (sitePermEquiv σ) id).mulVecLin := by
  rw [permuteSites]
  congr 1
  refine LinearMap.ext fun v ↦ funext fun x ↦ ?_
  simp [-sitePermEquiv_apply, mulVec, dotProduct, Matrix.one_apply, ite_mul]
  rfl

/-- The local unitaries by `U = 1` act trivially. -/
@[simp]
theorem localUnitary_one (Q : QCode (ι → α)) : localUnitary (fun _ ↦ 1) Q = Q := by
  rw [localUnitary, piKron_one, Matrix.mulVecLin_one, Submodule.map_id]

omit [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] in
/-- The trivial permutation of the sites acts trivially. -/
@[simp]
theorem permuteSites_one (Q : QCode (ι → α)) : permuteSites 1 Q = Q := by
  rw [permuteSites]
  exact (congrArg (Submodule.map · Q) (LinearMap.ext fun v ↦ rfl)).trans (Submodule.map_id Q)

omit [DecidableEq α] in
/-- Two rounds of local unitaries compose to the local unitaries by the products. -/
theorem localUnitary_localUnitary (U V : ι → Matrix α α ℂ) (Q : QCode (ι → α)) :
    localUnitary V (localUnitary U Q) = localUnitary (fun i ↦ V i * U i) Q := by
  rw [localUnitary, localUnitary, localUnitary, ← Submodule.map_comp, ← Matrix.mulVecLin_mul,
    piKron_mul]

omit [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] in
/-- Two permutations of the sites compose to the permutation by the product. -/
theorem permuteSites_permuteSites (σ τ : Equiv.Perm ι) (Q : QCode (ι → α)) :
    permuteSites τ (permuteSites σ Q) = permuteSites (τ * σ) Q := by
  rw [permuteSites, permuteSites, permuteSites, ← Submodule.map_comp]
  rfl

omit [DecidableEq α] in
/-- Local unitaries after a permutation of the sites are local unitaries before it, with the
factors moved along the permutation. -/
theorem localUnitary_permuteSites (σ : Equiv.Perm ι) (V : ι → Matrix α α ℂ)
    (Q : QCode (ι → α)) :
    localUnitary V (permuteSites σ Q) = permuteSites σ (localUnitary (fun i ↦ V (σ i)) Q) := by
  rw [localUnitary, localUnitary, permuteSites, permuteSites, ← Submodule.map_comp,
    ← Submodule.map_comp]
  congr 1
  ext v x
  simp only [LinearMap.comp_apply, LinearMap.funLeft_apply, Matrix.mulVecLin_apply, mulVec,
    dotProduct, piKron_apply]
  refine Fintype.sum_equiv (sitePermEquiv σ) _ _ fun y ↦ ?_
  rw [sitePermEquiv_apply, ← Equiv.prod_comp σ fun i ↦ V i (x i) (y i)]
  rfl

/-- Every code is equivalent to itself. -/
theorem IsEquivalent.refl (Q : QCode (ι → α)) : IsEquivalent Q Q :=
  ⟨1, fun _ ↦ 1, fun _ ↦ one_mem _, by simp⟩

/-- Equivalence of codes is symmetric. -/
theorem IsEquivalent.symm {Q Q' : QCode (ι → α)} (h : IsEquivalent Q Q') : IsEquivalent Q' Q := by
  obtain ⟨σ, U, hU, rfl⟩ := h
  refine ⟨σ⁻¹, fun i ↦ star (U (σ.symm i)), fun i ↦ Unitary.star_mem (hU _), ?_⟩
  have hstar : ∀ i, star (U i) * U i = 1 := fun i ↦ Matrix.mem_unitaryGroup_iff'.mp (hU i)
  rw [localUnitary_permuteSites, localUnitary_localUnitary, permuteSites_permuteSites]
  simp [hstar]

/-- Equivalence of codes is transitive. -/
theorem IsEquivalent.trans {Q Q' Q'' : QCode (ι → α)} (h : IsEquivalent Q Q')
    (h' : IsEquivalent Q' Q'') : IsEquivalent Q Q'' := by
  obtain ⟨σ, U, hU, rfl⟩ := h
  obtain ⟨τ, V, hV, rfl⟩ := h'
  refine ⟨τ * σ, fun i ↦ V (σ i) * U i, fun i ↦ mul_mem (hV _) (hU _), ?_⟩
  rw [localUnitary_permuteSites, localUnitary_localUnitary, permuteSites_permuteSites]

/-- Equivalent codes have the same dimension (Gottesman, Proposition 2.13, p. 42). -/
theorem IsEquivalent.finrank_eq {Q Q' : QCode (ι → α)} (h : IsEquivalent Q Q') :
    Module.finrank ℂ Q' = Module.finrank ℂ Q := by
  obtain ⟨σ, U, hU, rfl⟩ := h
  have hstar : ∀ i, (U i)ᴴ * U i = 1 := fun i ↦ Matrix.mem_unitaryGroup_iff'.mp (hU i)
  have hL : (piKron U)ᴴ * piKron U = 1 := by simp [piKron_conjTranspose, piKron_mul, hstar]
  rw [permuteSites_eq_map, finrank_map_of_isometry _ (conjTranspose_submatrix_one_mul _),
    localUnitary, finrank_map_of_isometry _ hL]

/-- Equivalent codes have the same distance bounds (Gottesman, Proposition 2.13, p. 42). -/
theorem IsEquivalent.distGE_iff {Q Q' : QCode (ι → α)} (h : IsEquivalent Q Q') (d : ℕ) :
    DistGE Q' d ↔ DistGE Q d := by
  obtain ⟨σ, U, hU, rfl⟩ := h
  have hstar : ∀ i, (U i)ᴴ * U i = 1 := fun i ↦ Matrix.mem_unitaryGroup_iff'.mp (hU i)
  have hstar' : ∀ i, U i * (U i)ᴴ = 1 := fun i ↦ Matrix.mem_unitaryGroup_iff.mp (hU i)
  have hL : (piKron U)ᴴ * piKron U = 1 := by simp [piKron_conjTranspose, piKron_mul, hstar]
  rw [permuteSites_eq_map, distGE_map_iff (conjTranspose_submatrix_one_mul _), localUnitary,
    distGE_map_iff hL]
  · refine fun S E hE ↦ ⟨S, le_rfl, ?_⟩
    rw [piKron_conjTranspose]
    exact hE.piKron_mul_mul_piKron hstar
  · refine fun S E hE ↦ ⟨S, le_rfl, ?_⟩
    rw [piKron_conjTranspose]
    exact hE.piKron_mul_mul_piKron hstar'
  · refine fun S E hE ↦ ⟨S.map σ.symm.toEmbedding, (Finset.card_map _).le, ?_⟩
    rw [conjTranspose_submatrix_one_mul_mul]
    exact hE.submatrix_comp_perm σ.symm
  · refine fun S E hE ↦ ⟨S.map σ.toEmbedding, (Finset.card_map _).le, ?_⟩
    rw [submatrix_one_mul_mul_conjTranspose]
    exact hE.submatrix_comp_perm σ

/-- Equivalent codes have the same distance (Gottesman, Proposition 2.13, p. 42). -/
theorem IsEquivalent.distance_eq {Q Q' : QCode (ι → α)} (h : IsEquivalent Q Q') :
    distance Q' = distance Q := by
  refine le_antisymm ?_ ?_ <;> refine ENat.forall_natCast_le_iff_le.mp fun d hd ↦ ?_
  · exact le_distance_iff.mpr ((h.distGE_iff d).mp (le_distance_iff.mp hd))
  · exact le_distance_iff.mpr ((h.distGE_iff d).mpr (le_distance_iff.mp hd))

end QCode
