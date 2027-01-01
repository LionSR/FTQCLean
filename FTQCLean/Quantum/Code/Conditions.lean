/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Basic
import FTQCLean.ForMathlib.Matrix.EuclideanBridge
import FTQCLean.ForMathlib.LinearAlgebra.ScalarOfForallSmul
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Equivalent forms of the detection and correction conditions

The detectable operators of a code and the error-correction conditions have several
equivalent descriptions, each convenient for a different use: through the orthogonal projector
onto the code, through an isometry whose range is the code, through an orthonormal basis of
the code, and through expectation values in single codewords. This file states them.

Source: Gottesman, Section 2.5: Definition 2.6 and Theorem 2.9 (p. 38), Theorem 2.7 (p. 36,
the matrix `C`), Proposition 2.11 (pp. 39-40).

## Main statements

* `QCode.mem_detectable_iff_projMatrix`: `E` is detectable exactly when `Π E Π = c Π`.
* `QCode.mem_detectable_iff_forall_projMatrix_mulVec`: the first part of Theorem 2.9: the
  condition of Definition 2.6, with a constant that may depend on the codeword, is equivalent
  to detectability.
* `QCode.detectable_top`: the whole state space detects only the scalar operators.
* `QCode.mem_detectable_range_iff`: `E` is detectable by the range of an isometry `U` exactly
  when `Uᴴ E U` is a scalar matrix.
* `QCode.mem_detectable_iff_of_orthonormal`: detectability tested on an orthonormal basis.
* `QCode.corrects_iff_diag`, `QCode.corrects_iff_conjTranspose_mul_self`,
  `QCode.corrects_iff_self_diag`, `QCode.corrects_iff_of_orthonormal`: the four variants of
  Proposition 2.11.
* `QCode.Corrects.exists_posSemidef`: the matrix `C` of the conditions can be taken positive
  semidefinite.
-/

open Matrix
open scoped ComplexOrder

namespace QCode

variable {m n k : Type*} [Fintype n]

section Projector

variable [DecidableEq n]

/-- The orthogonal projector onto a subspace is self-adjoint:
`⟨Π ψ, φ⟩ = ⟨ψ, Π φ⟩`. -/
theorem star_projMatrix_mulVec_dotProduct (Q : QCode n) (ψ φ : n → ℂ) :
    star (Q.projMatrix *ᵥ ψ) ⬝ᵥ φ = star ψ ⬝ᵥ (Q.projMatrix *ᵥ φ) := by
  rw [← star_dotProduct_conjTranspose_mulVec, Submodule.conjTranspose_projMatrix]

/-- The sesquilinear form of `Π E Π` is the form of `E` evaluated on the projections:
`⟨ψ, Π E Π φ⟩ = ⟨Π ψ, E (Π φ)⟩`. -/
theorem star_dotProduct_projMatrix_mul_mul_mulVec (Q : QCode n) (E : Matrix n n ℂ)
    (ψ φ : n → ℂ) :
    star ψ ⬝ᵥ ((Q.projMatrix * E * Q.projMatrix) *ᵥ φ) =
      star (Q.projMatrix *ᵥ ψ) ⬝ᵥ (E *ᵥ (Q.projMatrix *ᵥ φ)) := by
  have h := star_dotProduct_conjTranspose_mul_mul_mulVec Q.projMatrix Q.projMatrix E ψ φ
  rwa [Submodule.conjTranspose_projMatrix] at h

/-- An operator `E` is detectable by the code `Q` exactly when `Π E Π = c Π` for a scalar `c`,
where `Π` is the orthogonal projector onto `Q`
(Gottesman, Theorem 2.9, p. 38, in projector form). -/
theorem mem_detectable_iff_projMatrix {Q : QCode n} {E : Matrix n n ℂ} :
    E ∈ detectable Q ↔ ∃ c : ℂ, Q.projMatrix * E * Q.projMatrix = c • Q.projMatrix := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ext_of_star_dotProduct_mulVec fun ψ φ ↦ ?_⟩
    rw [star_dotProduct_projMatrix_mul_mul_mulVec,
      hc _ (Q.projMatrix_mulVec_mem ψ) _ (Q.projMatrix_mulVec_mem φ),
      Q.star_dotProduct_projMatrix_mulVec (Q.projMatrix_mulVec_mem ψ),
      star_projMatrix_mulVec_dotProduct, smul_mulVec, dotProduct_smul, smul_eq_mul]
  · rintro ⟨c, hc⟩
    refine ⟨c, fun ψ hψ φ hφ ↦ ?_⟩
    have h := star_dotProduct_projMatrix_mul_mul_mulVec Q E ψ φ
    rw [Q.projMatrix_mulVec_of_mem hψ, Q.projMatrix_mulVec_of_mem hφ, hc, smul_mulVec,
      dotProduct_smul, smul_eq_mul, Q.star_dotProduct_projMatrix_mulVec hψ] at h
    exact h.symm

/-- The first part of Theorem 2.9 (Gottesman, Definition 2.6 and Theorem 2.9, p. 38): the
code `Q` is an error-detecting code for `E` in the sense of Definition 2.6, that is,
`Π E ψ = c(E, ψ) ψ` for every codeword `ψ` with a constant that is allowed to depend on `ψ`,
exactly when `E` is detectable, that is, `⟨ψ, E φ⟩ = c(E) ⟨ψ, φ⟩` with one constant. -/
theorem mem_detectable_iff_forall_projMatrix_mulVec {Q : QCode n} {E : Matrix n n ℂ} :
    E ∈ detectable Q ↔ ∀ ψ ∈ Q, ∃ c : ℂ, (Q.projMatrix * E) *ᵥ ψ = c • ψ := by
  constructor
  · rintro ⟨c, hc⟩ ψ hψ
    have hmem : (Q.projMatrix * E) *ᵥ ψ ∈ Q := by
      rw [← mulVec_mulVec]
      exact Q.projMatrix_mulVec_mem _
    refine ⟨c, eq_of_forall_star_dotProduct_eq hmem (Q.smul_mem c hψ) fun φ hφ ↦ ?_⟩
    rw [← mulVec_mulVec, Q.star_dotProduct_projMatrix_mulVec hφ, hc φ hφ ψ hψ, dotProduct_smul,
      smul_eq_mul]
  · intro h
    let f : Q →ₗ[ℂ] Q := ((Q.projMatrix * E).mulVecLin).restrict fun ψ _ ↦ by
      rw [Matrix.mulVecLin_apply, ← mulVec_mulVec]
      exact Q.projMatrix_mulVec_mem _
    obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_exists_smul f fun ψ ↦ by
      obtain ⟨c, hc⟩ := h ψ ψ.property
      exact ⟨c, Subtype.ext hc⟩
    refine ⟨c, fun ψ hψ φ hφ ↦ ?_⟩
    have h := congrArg Subtype.val (LinearMap.congr_fun hc ⟨φ, hφ⟩)
    change (Q.projMatrix * E) *ᵥ φ = c • φ at h
    rw [← Q.star_dotProduct_projMatrix_mulVec hψ, mulVec_mulVec, h, dotProduct_smul,
      smul_eq_mul]

/-- The operators detectable by the whole state space are the scalar multiples of the
identity. -/
theorem detectable_top : detectable (⊤ : QCode n) = Submodule.span ℂ {1} := by
  refine le_antisymm (fun E hE ↦ ?_) ?_
  · obtain ⟨c, hc⟩ := mem_detectable_iff_projMatrix.mp hE
    rw [Submodule.projMatrix_top, Matrix.one_mul, Matrix.mul_one] at hc
    exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact one_mem_detectable _

/-- The compression `P A P` of an operator to the code. For a logical unitary this is its action
on the code space. -/
noncomputable def compress (Q : QCode n) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  Q.projMatrix * A * Q.projMatrix

theorem compress_one (Q : QCode n) : Q.compress 1 = Q.projMatrix := by
  simp [compress]

end Projector

section Isometry

variable [Fintype k] [DecidableEq k]

/-- An operator `E` is detectable by the range of an isometry `U` exactly when `Uᴴ E U` is a
scalar matrix. -/
theorem mem_detectable_range_iff {U : Matrix n k ℂ} (hU : Uᴴ * U = 1) {E : Matrix n n ℂ} :
    E ∈ detectable (LinearMap.range U.mulVecLin) ↔ ∃ c : ℂ, Uᴴ * E * U = c • 1 := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ext_of_star_dotProduct_mulVec fun ψ φ ↦ ?_⟩
    have h := hc (U *ᵥ ψ) ⟨ψ, rfl⟩ (U *ᵥ φ) ⟨φ, rfl⟩
    rw [star_dotProduct_conjTranspose_mul_mul_mulVec, h, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul, star_mulVec_dotProduct_mulVec_of_isometry hU]
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro _ ⟨ψ, rfl⟩ _ ⟨φ, rfl⟩
    have h := star_dotProduct_conjTranspose_mul_mul_mulVec U U E ψ φ
    rw [hc, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← h,
      star_mulVec_dotProduct_mulVec_of_isometry hU]

/-- The error-correction conditions for the range of an isometry `U`: `Uᴴ Eᴴ F U` is a scalar
matrix for all pairs of errors. -/
theorem corrects_range_iff [Fintype m] {U : Matrix n k ℂ} (hU : Uᴴ * U = 1)
    {𝓔 : Set (Matrix m n ℂ)} :
    Corrects (LinearMap.range U.mulVecLin) 𝓔 ↔
      ∀ E ∈ 𝓔, ∀ F ∈ 𝓔, ∃ c : ℂ, Uᴴ * (Eᴴ * F) * U = c • 1 := by
  simp only [Corrects, mem_detectable_range_iff hU]

end Isometry

section Orthonormal

variable {κ : Type*}

/-- Detectability can be tested on an orthonormal basis of the code: `E` is detectable exactly
when `⟨b i, E (b j)⟩ = c δ_{ij}` for a scalar `c`. -/
theorem mem_detectable_iff_of_orthonormal [DecidableEq κ] {Q : QCode n} {b : κ → n → ℂ}
    (hb : ∀ i j, star (b i) ⬝ᵥ b j = if i = j then 1 else 0)
    (hQ : Submodule.span ℂ (Set.range b) = Q) {E : Matrix n n ℂ} :
    E ∈ detectable Q ↔
      ∃ c : ℂ, ∀ i j, star (b i) ⬝ᵥ (E *ᵥ b j) = if i = j then c else 0 := by
  have hmem : ∀ i, b i ∈ Q := fun i ↦ hQ ▸ Submodule.subset_span ⟨i, rfl⟩
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun i j ↦ ?_⟩
    rw [hc _ (hmem i) _ (hmem j), hb]
    split_ifs <;> simp
  · rintro ⟨c, hc⟩
    refine ⟨c, fun ψ hψ φ hφ ↦ ?_⟩
    rw [← hQ] at hψ hφ
    induction hψ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hφ using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        rw [hc, hb]
        split_ifs <;> simp
      | zero => simp
      | add y z _ _ hy hz => rw [mulVec_add, dotProduct_add, dotProduct_add, hy, hz, mul_add]
      | smul a y _ hy =>
        rw [mulVec_smul, dotProduct_smul, dotProduct_smul, hy, smul_eq_mul, smul_eq_mul]
        ring
    | zero => simp
    | add x y _ _ hx hy => rw [star_add, add_dotProduct, add_dotProduct, hx, hy, mul_add]
    | smul a x _ hx =>
      rw [star_smul, smul_dotProduct, smul_dotProduct, hx, smul_eq_mul, smul_eq_mul]
      ring

end Orthonormal

section Variants

variable [Fintype m]

/-- First variant of the error-correction conditions (Gottesman, Proposition 2.11, item 1,
p. 39): it suffices to test single codewords, `⟨E ψ, F ψ⟩ = C(E, F) ⟨ψ, ψ⟩`.

**Book ambiguity:** the book writes `⟨ψ|Eᴴ F|ψ⟩ = C` for "all codewords `ψ`", which requires
the codewords to be normalized; here the factor `⟨ψ, ψ⟩` is written out. -/
theorem corrects_iff_diag {Q : QCode n} {𝓔 : Set (Matrix m n ℂ)} :
    Corrects Q 𝓔 ↔ ∀ E ∈ 𝓔, ∀ F ∈ 𝓔, ∃ C : ℂ, ∀ ψ ∈ Q,
      star (E *ᵥ ψ) ⬝ᵥ (F *ᵥ ψ) = C * (star ψ ⬝ᵥ ψ) := by
  simp only [Corrects, mem_detectable_iff_diag, star_mulVec_dotProduct_mulVec]

omit [Fintype n] in
/-- **Polarization** for products of operators: `Eᴴ F` is a combination of the four products
`(E + F)ᴴ (E + F)`, `(E + i F)ᴴ (E + i F)`, `Eᴴ E` and `Fᴴ F`. -/
theorem conjTranspose_mul_eq_polarization (E F : Matrix m n ℂ) :
    Eᴴ * F = (1 / 2 : ℂ) • ((E + F)ᴴ * (E + F) - Eᴴ * E - Fᴴ * F -
      Complex.I • ((E + Complex.I • F)ᴴ * (E + Complex.I • F) - Eᴴ * E - Fᴴ * F)) := by
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  simp only [conjTranspose_add, conjTranspose_smul, hI, Matrix.add_mul, Matrix.mul_add,
    Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, neg_smul, smul_neg, smul_add, smul_sub,
    smul_smul, Complex.I_mul_I, mul_one]
  module

/-- Second variant (Gottesman, Proposition 2.11, item 2, p. 39): for a subspace `𝓔` of errors
it suffices that `Eᴴ E` is detectable for every `E` in `𝓔`. -/
theorem corrects_iff_conjTranspose_mul_self {Q : QCode n}
    {𝓔 : Submodule ℂ (Matrix m n ℂ)} :
    Corrects Q (𝓔 : Set (Matrix m n ℂ)) ↔ ∀ E ∈ 𝓔, Eᴴ * E ∈ detectable Q := by
  refine ⟨fun h E hE ↦ h E hE E hE, fun h E hE F hF ↦ ?_⟩
  rw [conjTranspose_mul_eq_polarization]
  refine Submodule.smul_mem _ _ (sub_mem (sub_mem (sub_mem ?_ (h E hE)) (h F hF))
    (Submodule.smul_mem _ _ (sub_mem (sub_mem ?_ (h E hE)) (h F hF))))
  · exact h _ (add_mem hE hF)
  · exact h _ (add_mem hE (Submodule.smul_mem _ _ hF))

/-- Third variant (Gottesman, Proposition 2.11, item 3, p. 40): for a subspace `𝓔` of errors
it suffices that the squared length of `E ψ` is a multiple `C(E)` of the squared length of
`ψ` for every codeword `ψ` and every `E` in `𝓔`.

**Book ambiguity:** as in item 1, the book's formula presupposes normalized codewords. -/
theorem corrects_iff_self_diag {Q : QCode n} {𝓔 : Submodule ℂ (Matrix m n ℂ)} :
    Corrects Q (𝓔 : Set (Matrix m n ℂ)) ↔ ∀ E ∈ 𝓔, ∃ C : ℂ, ∀ ψ ∈ Q,
      star (E *ᵥ ψ) ⬝ᵥ (E *ᵥ ψ) = C * (star ψ ⬝ᵥ ψ) := by
  simp only [corrects_iff_conjTranspose_mul_self, mem_detectable_iff_diag,
    star_mulVec_dotProduct_mulVec]

/-- Fourth variant (Gottesman, Proposition 2.11, item 4, p. 40): for an orthonormal basis
`b` of the code, the conditions say `⟨E (b i), F (b j)⟩ = C(E, F) δ_{ij}`.

**Book erratum:** the book states this for an arbitrary basis of the code space. That is
false: for the code `Q = ℂ²` (one qubit, no redundancy), the error set `{1}` and the basis
`|0⟩, |+⟩`, the conditions hold but `⟨0|+⟩ ≠ 0`. The basis must be orthonormal, as here. -/
theorem corrects_iff_of_orthonormal {κ : Type*} [DecidableEq κ] {Q : QCode n}
    {b : κ → n → ℂ} (hb : ∀ i j, star (b i) ⬝ᵥ b j = if i = j then 1 else 0)
    (hQ : Submodule.span ℂ (Set.range b) = Q) {𝓔 : Set (Matrix m n ℂ)} :
    Corrects Q 𝓔 ↔ ∀ E ∈ 𝓔, ∀ F ∈ 𝓔, ∃ C : ℂ, ∀ i j,
      star (E *ᵥ b i) ⬝ᵥ (F *ᵥ b j) = if i = j then C else 0 := by
  simp only [Corrects, mem_detectable_iff_of_orthonormal hb hQ, star_mulVec_dotProduct_mulVec]

end Variants

section Gram

variable [Fintype m]

/-- The constants of the error-correction conditions for a finite family of errors form a
positive semidefinite matrix: if `Q` corrects the errors `E a` then there is a positive
semidefinite `C` with `⟨E a ψ, E b φ⟩ = C a b ⟨ψ, φ⟩` on `Q`
(Gottesman, proof of Theorem 2.7, p. 36: the matrix `C` is Hermitian). When `Q ≠ 0` the
matrix `C` is unique. -/
theorem Corrects.exists_posSemidef {κ : Type*} [Finite κ] {Q : QCode n}
    {E : κ → Matrix m n ℂ} (h : Corrects Q (Set.range E)) :
    ∃ C : Matrix κ κ ℂ, C.PosSemidef ∧ ∀ a b, ∀ ψ ∈ Q, ∀ φ ∈ Q,
      star (E a *ᵥ ψ) ⬝ᵥ (E b *ᵥ φ) = C a b * (star ψ ⬝ᵥ φ) := by
  by_cases hQ : ∃ ψ₀ ∈ Q, ψ₀ ≠ 0
  · obtain ⟨ψ₀, hψ₀, hne⟩ := hQ
    set s : ℂ := star ψ₀ ⬝ᵥ ψ₀
    have hs : s ≠ 0 := fun h0 ↦ hne (star_dotProduct_self_eq_zero.mp h0)
    let M : Matrix m κ ℂ := Matrix.of fun i a ↦ (E a *ᵥ ψ₀) i
    refine ⟨s⁻¹ • (Mᴴ * M), (posSemidef_conjTranspose_mul_self M).smul
      (inv_nonneg.mpr (star_dotProduct_self_nonneg ψ₀)), fun a b ψ hψ φ hφ ↦ ?_⟩
    obtain ⟨c, hc⟩ := corrects_iff_forall_exists.mp h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    have hMM : (Mᴴ * M) a b = star (E a *ᵥ ψ₀) ⬝ᵥ (E b *ᵥ ψ₀) := by
      simp [M, Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply]
    rw [Matrix.smul_apply, hMM, hc ψ₀ hψ₀ ψ₀ hψ₀, hc ψ hψ φ hφ, smul_eq_mul]
    change _ = s⁻¹ * (c * s) * _
    field_simp
  · push Not at hQ
    refine ⟨0, .zero, fun a b ψ hψ φ _ ↦ ?_⟩
    simp [hQ ψ hψ]

end Gram

end QCode
