/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.Correction
import FTQCLean.Quantum.Channel.Operations
import FTQCLean.Quantum.Code.Encoder
import FTQCLean.Quantum.Code.Equivalence
import FTQCLean.Quantum.Register.Support
import QICLean.Algebra.Unitary.MatrixGramUnitary

/-!
# Decoders of equivalent codes, and unitaries between subspaces

**Equivalent codes are equally easy to decode.** If `Q'` is obtained from `Q` by one-site unitaries
`U i` and a permutation `σ` of the sites, a decoder of `Q'` is: undo the permutation, apply `(U i)†`
to each site, and run the decoder of `Q`. The extra work is one relabelling of the sites and one
one-site gate per site (`QCode.conjTranspose_equivalenceMatrix`). The new decoder corrects the
errors `W E W†`, `W` the product of the permutation and the one-site unitaries; when the decoder of
`Q` corrects all `t`-site errors, so does the decoder of `Q'`, because conjugation by `W` keeps the
number of sites of an error (`QCode.IsEquivalent.exists_decoder`).

**Any subspace is carried to any other of the same dimension by a unitary**
(`QCode.exists_unitary_map_eq`): the opening remark of Chapter 6, which contrasts general unitaries
with Clifford unitaries.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 2.5, the remark after Proposition 2.13, and the introduction of Chapter 6.

## Main definitions

* `QCode.equivalenceMatrix σ U`: the unitary `W`, the one-site unitaries `U` followed by the
  permutation `σ`.

## Main statements

* `IsQECCWith.of_unitary`: transport of a decoder along a unitary.
* `QCode.IsEquivalent.exists_decoder`: the decoder of an equivalent code.
* `QCode.exists_unitary_map_eq`.
-/

open Matrix

/-- **Transport of a decoder along a unitary.** If `D` decodes `U` against the errors `𝓔` and `W`
is unitary, then `W†` followed by `D` decodes `W U` against all `F` with `W† F W ∈ 𝓔`. -/
theorem IsQECCWith.of_unitary {n k : Type} [Fintype n] [Fintype k] [DecidableEq n]
    {U : Matrix n k ℂ} {D : KrausFamily n k} {𝓔 : Set (Matrix n n ℂ)} (h : IsQECCWith U D 𝓔)
    {W : Matrix n n ℂ} (hW : W ∈ unitaryGroup n ℂ) :
    IsQECCWith (W * U) (D.comp (KrausFamily.single Wᴴ)) {F | Wᴴ * F * W ∈ 𝓔} := by
  have hW'' : W * Wᴴ = 1 := Unitary.mul_star_self_of_mem hW
  refine ⟨h.1.comp ?_, fun F hF ψ => ?_⟩
  · rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, conjTranspose_conjTranspose,
      hW'']
  · obtain ⟨c, hc⟩ := h.2 _ hF ψ
    refine ⟨c, ?_⟩
    have hv : (Wᴴ * F * W) *ᵥ (U *ᵥ ψ) = Wᴴ *ᵥ (F *ᵥ ((W * U) *ᵥ ψ)) := by
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [KrausFamily.map_comp, KrausFamily.map_single, mul_vecMulVec, vecMulVec_mul, ← star_mulVec,
      ← hc, hv]

namespace QCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : Type} [Fintype α] [DecidableEq α]

/-- The unitary of an equivalence of codes: the product of the one-site matrices `U i`, followed by
the permutation `σ` of the sites. -/
def equivalenceMatrix (σ : Equiv.Perm ι) (U : ι → Matrix α α ℂ) :
    Matrix (ι → α) (ι → α) ℂ :=
  (1 : Matrix (ι → α) (ι → α) ℂ).submatrix (sitePermEquiv σ) id * piKron U

theorem permuteSites_localUnitary_eq_map (σ : Equiv.Perm ι) (U : ι → Matrix α α ℂ)
    (Q : QCode (ι → α)) :
    permuteSites σ (localUnitary U Q) = Q.map (equivalenceMatrix σ U).mulVecLin := by
  rw [permuteSites_eq_map, localUnitary, equivalenceMatrix, mulVecLin_mul, Submodule.map_comp]

/-- **The cost of the change of code**: the adjoint of the unitary of an equivalence is the inverse
permutation of the sites followed by one one-site gate `(U i)†` per site. -/
theorem conjTranspose_equivalenceMatrix (σ : Equiv.Perm ι) (U : ι → Matrix α α ℂ) :
    (equivalenceMatrix σ U)ᴴ =
      piKron (fun i => (U i)ᴴ) *
        (1 : Matrix (ι → α) (ι → α) ℂ).submatrix (sitePermEquiv σ⁻¹) id := by
  rw [equivalenceMatrix, conjTranspose_mul, piKron_conjTranspose]
  congr 1
  refine Matrix.ext fun x y => ?_
  change star ((1 : Matrix (ι → α) (ι → α) ℂ) (sitePermEquiv σ y) x) =
    (1 : Matrix (ι → α) (ι → α) ℂ) (sitePermEquiv σ⁻¹ x) y
  have h : sitePermEquiv σ y = x ↔ sitePermEquiv σ⁻¹ x = y :=
    ⟨fun h => by rw [← h]; exact (sitePermEquiv σ).symm_apply_apply y,
      fun h => by rw [← h]; exact (sitePermEquiv σ).apply_symm_apply x⟩
  rw [Matrix.one_apply, Matrix.one_apply, apply_ite star, star_one, star_zero]
  exact if_congr h rfl rfl

theorem equivalenceMatrix_mem_unitaryGroup (σ : Equiv.Perm ι) {U : ι → Matrix α α ℂ}
    (hU : ∀ i, U i ∈ unitaryGroup α ℂ) : equivalenceMatrix σ U ∈ unitaryGroup (ι → α) ℂ := by
  refine mem_unitaryGroup_iff'.2 ?_
  rw [star_eq_conjTranspose, equivalenceMatrix, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ (piKron U), conjTranspose_submatrix_one_mul, Matrix.one_mul,
    piKron_conjTranspose, piKron_mul]
  simp only [← star_eq_conjTranspose, fun i => mem_unitaryGroup_iff'.1 (hU i), piKron_one]

/-- Conjugation by the unitary of an equivalence maps `t`-site errors to `t`-site errors. -/
theorem conjTranspose_mul_mul_equivalenceMatrix_mem_siteErrors (σ : Equiv.Perm ι)
    {U : ι → Matrix α α ℂ} (hU : ∀ i, U i ∈ unitaryGroup α ℂ) {t : ℕ}
    {F : Matrix (ι → α) (ι → α) ℂ} (hF : F ∈ siteErrors (fun _ : ι => α) t) :
    (equivalenceMatrix σ U)ᴴ * F * equivalenceMatrix σ U ∈ siteErrors (fun _ : ι => α) t := by
  let L : Matrix (ι → α) (ι → α) ℂ →ₗ[ℂ] Matrix (ι → α) (ι → α) ℂ :=
    (LinearMap.mulRight ℂ (equivalenceMatrix σ U)).comp
      (LinearMap.mulLeft ℂ (equivalenceMatrix σ U)ᴴ)
  suffices h : siteErrors (fun _ : ι => α) t ≤ (siteErrors (fun _ : ι => α) t).comap L from h hF
  refine iSup_le fun S E hE => ?_
  have hE' : E.IsSupportedOn S.val := hE
  have h1 := (hE'.submatrix_perm σ⁻¹).piKron_mul_mul_piKron (U := U) (V := fun i => (U i)ᴴ)
    fun i => mem_unitaryGroup_iff'.1 (hU i)
  have h2 : L E = piKron (fun i => (U i)ᴴ) *
      E.submatrix (fun x => x ∘ ⇑σ⁻¹) (fun x => x ∘ ⇑σ⁻¹) * piKron U := by
    change (equivalenceMatrix σ U)ᴴ * E * equivalenceMatrix σ U = _
    have h3 := conjTranspose_submatrix_one_mul_mul (sitePermEquiv (α := α) σ) E
    rw [equivalenceMatrix, conjTranspose_mul, piKron_conjTranspose]
    calc _ = piKron (fun i => (U i)ᴴ) *
          (((1 : Matrix (ι → α) (ι → α) ℂ).submatrix (sitePermEquiv σ) id)ᴴ * E *
            (1 : Matrix (ι → α) (ι → α) ℂ).submatrix (sitePermEquiv σ) id) * piKron U := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h3]; rfl
  rw [Submodule.mem_comap, h2]
  exact h1.mem_siteErrors (by rw [Finset.card_map]; exact S.property)

/-- **Equivalent codes are equally easy to decode** (Gottesman, Section 2.5, the remark after
Proposition 2.13). If `Q'` is equivalent to `Q`, there are a permutation `σ` and one-site unitaries
`U`, with unitary `W`, such that for every encoder of `Q` and every decoder `D` of it that corrects
all `t`-site errors, `W` after the encoder is an encoder of `Q'`, and `W†` followed by `D` is a
decoder of it that corrects all `t`-site errors. By `conjTranspose_equivalenceMatrix` the unitary
`W†` is a relabelling of the sites and one gate on each site. -/
theorem IsEquivalent.exists_decoder {Q Q' : QCode (ι → α)} (h : IsEquivalent Q Q') :
    ∃ (σ : Equiv.Perm ι) (U : ι → Matrix α α ℂ), (∀ i, U i ∈ unitaryGroup α ℂ) ∧
      ∀ {k : Type} [Fintype k] [DecidableEq k] (E : Encoder Q k),
        ∃ E' : Encoder Q' k, E'.toMatrix = equivalenceMatrix σ U * E.toMatrix ∧
          ∀ (D : KrausFamily (ι → α) k) (t : ℕ),
            IsQECCWith E.toMatrix D (siteErrors (fun _ : ι => α) t) →
            IsQECCWith E'.toMatrix (D.comp (KrausFamily.single (equivalenceMatrix σ U)ᴴ))
              (siteErrors (fun _ : ι => α) t) := by
  obtain ⟨σ, U, hU, rfl⟩ := h
  have hW := equivalenceMatrix_mem_unitaryGroup σ hU
  have hW' : (equivalenceMatrix σ U)ᴴ * equivalenceMatrix σ U = 1 :=
    Unitary.star_mul_self_of_mem hW
  refine ⟨σ, U, hU, fun {k} _ _ E => ⟨⟨equivalenceMatrix σ U * E.toMatrix, ?_, ?_⟩, rfl,
    fun D t hD => ?_⟩⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ E.toMatrix, hW',
      Matrix.one_mul, E.isometry]
  · rw [mulVecLin_mul, LinearMap.range_comp, E.range_eq, permuteSites_localUnitary_eq_map]
  · exact (hD.of_unitary hW).mono fun F hF =>
      conjTranspose_mul_mul_equivalenceMatrix_mem_siteErrors σ hU hF

/-- **A unitary takes any subspace to any other of the same dimension** (Gottesman, introduction
of Chapter 6). -/
theorem exists_unitary_map_eq {n : Type*} [Fintype n] [DecidableEq n] {Q Q' : QCode n}
    (h : Module.finrank ℂ Q = Module.finrank ℂ Q') :
    ∃ W ∈ unitaryGroup n ℂ, Q.map W.mulVecLin = Q' := by
  obtain ⟨V, hV, hQ⟩ := Submodule.exists_isometry_range_eq Q
  obtain ⟨V', hV', hQ'⟩ : ∃ V' : Matrix n (Fin (Module.finrank ℂ Q)) ℂ,
      V'ᴴ * V' = 1 ∧ LinearMap.range V'.mulVecLin = Q' := by
    rw [h]
    exact Submodule.exists_isometry_range_eq Q'
  obtain ⟨W, hW⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq V' V (hV'.trans hV.symm)
  exact ⟨W, W.property, by rw [← hQ, ← LinearMap.range_comp, ← mulVecLin_mul, ← hW, hQ']⟩

end QCode
