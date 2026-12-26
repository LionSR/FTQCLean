/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.KrausFamily
import FTQCLean.Quantum.Code.Conditions
import FTQCLean.Quantum.Code.Encoder
/-!
# Error correction by a decoding operation

The operational definition of a quantum error-correcting code: an encoder `U` and a set `𝓔`
of errors form a code when some quantum channel `D`, the decoder, undoes every error of `𝓔`
on every encoded state, up to a factor. This file states the definition and its
consequences, among them that the range of the encoder satisfies the error-correction
conditions `QCode.Corrects`, which are the working definition elsewhere. The converse, the
construction of a decoder from the conditions, is the theorem `QCode.Corrects.isQECC`.

The basis types are in `Type` here, as for `KrausFamily`.

Source: Gottesman, Section 2.3, Definition 2.1 (p. 31), Propositions 2.2 and 2.3
(pp. 31-32); Section 2.4, Theorem 2.4 and Corollary 2.5 (p. 33); Section 2.5, Theorem 2.7
(p. 36), necessity.

## Main definitions

* `IsQECCWith U D 𝓔`: the channel `D` decodes the encoder `U` against the errors `𝓔`.
* `IsQECC U 𝓔`: some channel does.

## Main statements

* `IsQECCWith.exists_scalar`, `IsQECCWith.exists_const`, `IsQECCWith.map_conj`:
  Proposition 2.2: the factor does not depend on the encoded state.
* `isQECCWith_iff_forall_exists_scalar`: a decoder is a channel whose Kraus operators act on
  the corrupted encoded states by scalars.
* `isQECC_congr_range`: Proposition 2.3: the property depends only on the range of the
  encoder.
* `IsQECCWith.span`, `isQECCWith_span_iff`, `IsQECCWith.of_subset_span`: Theorem 2.4 and
  Corollary 2.5: a decoder for a set of errors decodes their span.
* `IsQECCWith.map_map_eq`: a decoder for `𝓔` inverts, on encoded states, every channel whose
  Kraus operators lie in the span of `𝓔`.
* `IsQECC.corrects`: Theorem 2.7, necessity: if a decoder exists then the error-correction
  conditions hold.
-/

open Matrix
open scoped ComplexOrder

variable {n m k : Type} [Fintype n] [Fintype m] [Fintype k] [DecidableEq m]

/-- The quantum channel `D` decodes the encoder `U` against the set `𝓔` of errors
(Gottesman, Definition 2.1, p. 31): for every error `E` of `𝓔` and every vector `ψ` of the
logical system, `D` maps the projector onto `E U ψ` to a multiple of the projector onto `ψ`.
The factor is allowed to depend on `E` and on `ψ`.

The definition in the book also asks that `U` be an isometry; this is a hypothesis of the
statements that need it, and is part of the structure `Encoder`. -/
def IsQECCWith (U : Matrix n k ℂ) (D : KrausFamily m k) (𝓔 : Set (Matrix m n ℂ)) : Prop :=
  D.IsTP ∧ ∀ E ∈ 𝓔, ∀ ψ : k → ℂ, ∃ c : ℂ,
    D.map (vecMulVec (E *ᵥ U *ᵥ ψ) (star (E *ᵥ U *ᵥ ψ))) = c • vecMulVec ψ (star ψ)

/-- The encoder `U` and the set `𝓔` of errors form a quantum error-correcting code
(Gottesman, Definition 2.1, p. 31): some quantum channel decodes `U` against `𝓔`. -/
def IsQECC (U : Matrix n k ℂ) (𝓔 : Set (Matrix m n ℂ)) : Prop :=
  ∃ D : KrausFamily m k, IsQECCWith U D 𝓔

section Basic

variable {U : Matrix n k ℂ} {D : KrausFamily m k} {𝓔 𝓕 : Set (Matrix m n ℂ)}

theorem IsQECCWith.isTP (h : IsQECCWith U D 𝓔) : D.IsTP :=
  h.1

/-- A decoder for a set of errors is a decoder for every subset. -/
theorem IsQECCWith.mono (h : IsQECCWith U D 𝓔) (hsub : 𝓕 ⊆ 𝓔) : IsQECCWith U D 𝓕 :=
  ⟨h.1, fun E hE ↦ h.2 E (hsub hE)⟩

theorem IsQECC.mono (h : IsQECC U 𝓔) (hsub : 𝓕 ⊆ 𝓔) : IsQECC U 𝓕 :=
  h.imp fun _ hD ↦ hD.mono hsub

/-- If a sum of rank-one projectors `∑ i, |v i⟩⟨v i|` is a multiple of the projector onto `ψ`,
then each `v i` is orthogonal to every vector `φ` orthogonal to `ψ`. -/
theorem star_dotProduct_eq_zero_of_sum_vecMulVec_eq {ι : Type*} [Fintype ι] {v : ι → k → ℂ}
    {ψ φ : k → ℂ} {c : ℂ} (h : ∑ i, vecMulVec (v i) (star (v i)) = c • vecMulVec ψ (star ψ))
    (hφ : star φ ⬝ᵥ ψ = 0) (i : ι) : star φ ⬝ᵥ v i = 0 := by
  have key := congrArg (fun M ↦ star φ ⬝ᵥ M *ᵥ φ) h
  simp only [sum_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_sum, dotProduct_smul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, hφ] at key
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ (star φ ⬝ᵥ v j) * (star (v j) ⬝ᵥ φ) := fun j _ ↦ by
    rw [star_dotProduct (v j) φ]
    exact mul_star_self_nonneg _
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by simpa [mul_comm] using key) i
    (Finset.mem_univ _)
  rw [star_dotProduct (v i) φ] at hi
  simpa using hi

omit [Fintype k] in
/-- If a sum of rank-one projectors `∑ i, |v i⟩⟨v i|` is a multiple of the projector onto `ψ`,
then every vector `v i` is a multiple of `ψ`. -/
theorem exists_smul_of_sum_vecMulVec_eq [Finite k] {ι : Type*} [Fintype ι] {v : ι → k → ℂ}
    {ψ : k → ℂ} {c : ℂ} (h : ∑ i, vecMulVec (v i) (star (v i)) = c • vecMulVec ψ (star ψ))
    (i : ι) : ∃ a : ℂ, v i = a • ψ := by
  have := Fintype.ofFinite k
  set a : ℂ := (star ψ ⬝ᵥ v i) / (star ψ ⬝ᵥ ψ)
  set φ := v i - a • ψ
  have hφψ : star φ ⬝ᵥ ψ = 0 := by
    rw [star_dotProduct]
    by_cases hψ : ψ = 0
    · simp [hψ]
    have hne : star ψ ⬝ᵥ ψ ≠ 0 := mt star_dotProduct_self_eq_zero.mp hψ
    simp [φ, a, dotProduct_sub, div_mul_cancel₀ _ hne]
  refine ⟨a, sub_eq_zero.mp (star_dotProduct_self_eq_zero.mp ?_)⟩
  change star φ ⬝ᵥ (v i - a • ψ) = 0
  rw [dotProduct_sub, dotProduct_smul, star_dotProduct_eq_zero_of_sum_vecMulVec_eq h hφψ i,
    hφψ, smul_zero, sub_zero]

/-- The projector onto `A ψ` is the conjugation by `A` of the projector onto `ψ`. -/
theorem vecMulVec_mulVec_star {l : Type*} (A : Matrix l k ℂ) (ψ : k → ℂ) :
    vecMulVec (A *ᵥ ψ) (star (A *ᵥ ψ)) = A * vecMulVec ψ (star ψ) * Aᴴ := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

omit [Fintype m] [DecidableEq m] in
/-- The projector onto `E U ψ` is `E U |ψ⟩⟨ψ| Uᴴ Eᴴ`. -/
theorem vecMulVec_mulVec_mulVec_star (E : Matrix m n ℂ) (U : Matrix n k ℂ) (ψ : k → ℂ) :
    vecMulVec (E *ᵥ U *ᵥ ψ) (star (E *ᵥ U *ᵥ ψ)) = E * U * vecMulVec ψ (star ψ) * Uᴴ * Eᴴ := by
  rw [mulVec_mulVec, vecMulVec_mulVec_star, conjTranspose_mul, Matrix.mul_assoc _ Uᴴ]

omit [DecidableEq m] in
/-- If every Kraus operator of `D`, composed with `F` and `U`, is the scalar `a j`, then `D`
maps `F U ρ Uᴴ Fᴴ` to `(∑ j, |a j|²) ρ`. -/
theorem KrausFamily.map_mul_mul_conjTranspose_eq_smul [DecidableEq k] (D : KrausFamily m k)
    {F : Matrix m n ℂ} {a : D.Index → ℂ} (ha : ∀ j, D.op j * F * U = a j • 1)
    (ρ : Matrix k k ℂ) : D.map (F * U * ρ * Uᴴ * Fᴴ) = (∑ j, a j * star (a j)) • ρ := by
  rw [KrausFamily.map_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : D.op j * (F * U * ρ * Uᴴ * Fᴴ) * (D.op j)ᴴ =
      D.op j * F * U * ρ * (D.op j * F * U)ᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h, ha]
  simp [smul_smul, mul_comm]

/-- For a quantum channel `D`, the matrix `Uᴴ Eᴴ F V` is the sum over the Kraus operators of
`(D_j E U)ᴴ (D_j F V)`. -/
theorem KrausFamily.IsTP.conjTranspose_mul_mul_eq_sum {D : KrausFamily m k}
    (hD : D.IsTP) {l : Type*} (E F : Matrix m n ℂ) (U V : Matrix n l ℂ) :
    Uᴴ * (Eᴴ * F) * V = ∑ j, (D.op j * E * U)ᴴ * (D.op j * F * V) := by
  calc Uᴴ * (Eᴴ * F) * V = Uᴴ * (Eᴴ * (∑ j, (D.op j)ᴴ * D.op j) * F) * V := by
        rw [show ∑ j, (D.op j)ᴴ * D.op j = 1 from hD, Matrix.mul_one]
    _ = ∑ j, (D.op j * E * U)ᴴ * (D.op j * F * V) := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]

/-- **The decoder acts by scalars** (Gottesman, Proposition 2.2, p. 31, in terms of Kraus
operators): if `D` decodes `U` against `𝓔`, then every Kraus operator of `D`, composed with
an error of `𝓔` and the encoder, is a multiple of the identity of the logical system. In the
purified picture of the book, this says that the state of the ancilla after decoding does not
depend on the encoded state. -/
theorem IsQECCWith.exists_scalar [DecidableEq k] (h : IsQECCWith U D 𝓔) {E : Matrix m n ℂ}
    (hE : E ∈ 𝓔) (j : D.Index) : ∃ a : ℂ, D.op j * E * U = a • (1 : Matrix k k ℂ) := by
  refine Matrix.exists_eq_smul_one_of_forall_exists_smul _ fun ψ ↦ ?_
  obtain ⟨c, hc⟩ := h.2 E hE ψ
  rw [KrausFamily.map_apply] at hc
  simp only [← vecMulVec_mulVec_star, mulVec_mulVec] at hc
  simpa [Matrix.mul_assoc] using exists_smul_of_sum_vecMulVec_eq hc j

/-- A channel decodes `U` against `𝓔` exactly when it is trace preserving and each of its
Kraus operators, composed with an error of `𝓔` and the encoder, is a scalar multiple of the
identity (Gottesman, Proposition 2.2, p. 31). -/
theorem isQECCWith_iff_forall_exists_scalar [DecidableEq k] :
    IsQECCWith U D 𝓔 ↔ D.IsTP ∧ ∀ E ∈ 𝓔, ∀ j, ∃ a : ℂ, D.op j * E * U = a • 1 := by
  refine ⟨fun h ↦ ⟨h.1, fun E hE j ↦ h.exists_scalar hE j⟩, fun ⟨hD, h⟩ ↦ ⟨hD, ?_⟩⟩
  intro E hE ψ
  choose a ha using h E hE
  exact ⟨_, by rw [vecMulVec_mulVec_mulVec_star, D.map_mul_mul_conjTranspose_eq_smul ha]⟩


/-- **The factor does not depend on the state** (Gottesman, Proposition 2.2, p. 31): if `D`
decodes `U` against `𝓔`, then for every error `E` of `𝓔` one factor `c` serves all vectors
`ψ` of the logical system. -/
theorem IsQECCWith.exists_const (h : IsQECCWith U D 𝓔) {E : Matrix m n ℂ}
    (hE : E ∈ 𝓔) : ∃ c : ℂ, ∀ ψ : k → ℂ,
      D.map (vecMulVec (E *ᵥ U *ᵥ ψ) (star (E *ᵥ U *ᵥ ψ))) = c • vecMulVec ψ (star ψ) := by
  classical
  choose a ha using h.exists_scalar hE
  exact ⟨_, fun ψ ↦ by
    rw [vecMulVec_mulVec_mulVec_star, D.map_mul_mul_conjTranspose_eq_smul ha]⟩

/-- The form of Proposition 2.2 for density matrices (Gottesman, p. 31): if `D` decodes `U`
against `𝓔`, then for every error `E` of `𝓔` there is a factor `c` such that `D` maps
`E U ρ Uᴴ Eᴴ` to `c • ρ` for every matrix `ρ` of the logical system. -/
theorem IsQECCWith.map_conj (h : IsQECCWith U D 𝓔) {E : Matrix m n ℂ}
    (hE : E ∈ 𝓔) : ∃ c : ℂ, ∀ ρ : Matrix k k ℂ, D.map (E * U * ρ * Uᴴ * Eᴴ) = c • ρ := by
  classical
  choose a ha using h.exists_scalar hE
  exact ⟨_, D.map_mul_mul_conjTranspose_eq_smul ha⟩

/-- The operators `E` for which `A E B` is a multiple of `M` form a subspace: if every operator of
`𝓔` has this property, so has every operator of its span. -/
theorem exists_mul_mul_eq_smul_of_mem_span {k l m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix k m ℂ} {B : Matrix n l ℂ} {M : Matrix k l ℂ} {𝓔 : Set (Matrix m n ℂ)}
    (h : ∀ E ∈ 𝓔, ∃ c : ℂ, A * E * B = c • M) {E : Matrix m n ℂ} (hE : E ∈ Submodule.span ℂ 𝓔) :
    ∃ c : ℂ, A * E * B = c • M := by
  induction hE using Submodule.span_induction with
  | mem E hE => exact h E hE
  | zero => exact ⟨0, by simp⟩
  | add E F _ _ hE hF =>
    obtain ⟨a, ha⟩ := hE
    obtain ⟨b, hb⟩ := hF
    exact ⟨a + b, by rw [Matrix.mul_add, Matrix.add_mul, ha, hb, add_smul]⟩
  | smul c E _ hE =>
    obtain ⟨a, ha⟩ := hE
    exact ⟨c * a, by rw [Matrix.mul_smul, Matrix.smul_mul, ha, smul_smul]⟩

/-- **Linearity of error correction** (Gottesman, Theorem 2.4, p. 33): a quantum channel that
decodes `U` against a set of errors decodes `U` against every linear combination of them. -/
theorem IsQECCWith.span (h : IsQECCWith U D 𝓔) :
    IsQECCWith U D (Submodule.span ℂ 𝓔 : Set (Matrix m n ℂ)) := by
  classical
  rw [isQECCWith_iff_forall_exists_scalar] at h ⊢
  exact ⟨h.1, fun F hF j ↦ exists_mul_mul_eq_smul_of_mem_span (fun E hE ↦ h.2 E hE j) hF⟩

/-- Theorem 2.4 as an equivalence (Gottesman, p. 33): decoding a set of errors and decoding
its span are the same. -/
theorem isQECCWith_span_iff :
    IsQECCWith U D (Submodule.span ℂ 𝓔 : Set (Matrix m n ℂ)) ↔ IsQECCWith U D 𝓔 :=
  ⟨fun h ↦ h.mono Submodule.subset_span, fun h ↦ h.span⟩

theorem isQECC_span_iff :
    IsQECC U (Submodule.span ℂ 𝓔 : Set (Matrix m n ℂ)) ↔ IsQECC U 𝓔 :=
  exists_congr fun _ ↦ isQECCWith_span_iff

/-- **Correcting a spanning set suffices** (Gottesman, Corollary 2.5, p. 33): a decoder for
the errors `𝓔` is a decoder for every set of errors contained in their span. For a register
of qubits, the span of the Pauli errors of weight at most `t` is the space of all errors on
at most `t` qubits. -/
theorem IsQECCWith.of_subset_span (h : IsQECCWith U D 𝓔)
    (hsub : 𝓕 ⊆ Submodule.span ℂ 𝓔) : IsQECCWith U D 𝓕 :=
  h.span.mono hsub

/-- **A decoder inverts every channel made of correctable errors** (Gottesman, Section 2.4,
the consequence of Theorem 2.4 drawn on p. 33): if `D` decodes the isometry `U` against `𝓔`,
and `N` is a quantum channel whose Kraus operators are linear combinations of errors of `𝓔`,
then encoding, then `N`, then `D`, is the identity on the matrices of the logical system. -/
theorem IsQECCWith.map_map_eq [DecidableEq k] [DecidableEq n] (h : IsQECCWith U D 𝓔)
    (hU : Uᴴ * U = 1) {N : KrausFamily n m} (hN : N.IsTP)
    (hmem : ∀ i, N.op i ∈ Submodule.span ℂ 𝓔) (ρ : Matrix k k ℂ) :
    D.map (N.map (U * ρ * Uᴴ)) = ρ := by
  choose a ha using fun i ↦ h.span.exists_scalar (hmem i)
  have hsum : (∑ i, ∑ j, a i j * star (a i j)) • (1 : Matrix k k ℂ) = 1 := by
    have h1 : ∑ i, Uᴴ * ((N.op i)ᴴ * N.op i) * U = 1 := by
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, show ∑ i, (N.op i)ᴴ * N.op i = 1 from hN,
        Matrix.mul_one, hU]
    rw [Finset.sum_smul]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h1
    rw [h.isTP.conjTranspose_mul_mul_eq_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ha i j]
    simp [smul_smul]
  have hmap : ∀ i, D.map (N.op i * (U * ρ * Uᴴ) * (N.op i)ᴴ) =
      (∑ j, a i j * star (a i j)) • ρ := fun i ↦ by
    rw [← D.map_mul_mul_conjTranspose_eq_smul (ha i)]
    simp only [Matrix.mul_assoc]
  rw [KrausFamily.map_apply N, map_sum]
  simp only [hmap]
  rw [← Finset.sum_smul, ← Matrix.one_mul ρ, ← Matrix.smul_mul, hsum]

end Basic

section Bridges

variable [DecidableEq k] {𝓔 : Set (Matrix m n ℂ)}

/-- A decoder for `U`, followed by a unitary `Wᴴ`, decodes `U W`: the family of the operators
`Wᴴ D_j` (Gottesman, proof of Proposition 2.3, p. 32). -/
theorem IsQECC.mul_unitary {U : Matrix n k ℂ} (h : IsQECC U 𝓔) {W : Matrix k k ℂ}
    (hW₁ : Wᴴ * W = 1) (hW₂ : W * Wᴴ = 1) : IsQECC (U * W) 𝓔 := by
  obtain ⟨D, hD⟩ := h
  rw [isQECCWith_iff_forall_exists_scalar] at hD
  refine ⟨⟨D.Index, fun j ↦ Wᴴ * D.op j⟩, isQECCWith_iff_forall_exists_scalar.mpr ⟨?_, ?_⟩⟩
  · change ∑ j, (Wᴴ * D.op j)ᴴ * (Wᴴ * D.op j) = 1
    have hs : ∑ j, (Wᴴ * D.op j)ᴴ * (Wᴴ * D.op j) = ∑ j, (D.op j)ᴴ * D.op j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc W, hW₂, Matrix.one_mul]
    rw [hs]
    exact hD.1
  · intro E hE j
    obtain ⟨a, ha⟩ := hD.2 E hE j
    refine ⟨a, ?_⟩
    change Wᴴ * D.op j * E * (U * W) = a • 1
    rw [show Wᴴ * D.op j * E * (U * W) = Wᴴ * (D.op j * E * U) * W by
        simp only [Matrix.mul_assoc], ha, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hW₁]

/-- **Only the code space matters** (Gottesman, Proposition 2.3, p. 32): for two isometric
encoders with the same range, one forms a quantum error-correcting code with the set `𝓔` of
errors if and only if the other does. -/
theorem isQECC_congr_range {U₁ U₂ : Matrix n k ℂ} (h₁ : U₁ᴴ * U₁ = 1) (h₂ : U₂ᴴ * U₂ = 1)
    (hr : LinearMap.range U₁.mulVecLin = LinearMap.range U₂.mulVecLin) :
    IsQECC U₁ 𝓔 ↔ IsQECC U₂ 𝓔 := by
  let V₁ : Encoder (LinearMap.range U₂.mulVecLin) k := ⟨U₁, h₁, hr⟩
  let V₂ : Encoder (LinearMap.range U₂.mulVecLin) k := ⟨U₂, h₂, rfl⟩
  obtain ⟨W, hW₁, hW₂, hW⟩ := V₁.exists_unitary_eq_mul V₂
  obtain ⟨W', hW₁', hW₂', hW'⟩ := V₂.exists_unitary_eq_mul V₁
  exact ⟨fun h ↦ (show V₂.toMatrix = U₂ from rfl) ▸ hW ▸ h.mul_unitary hW₁ hW₂,
    fun h ↦ (show V₁.toMatrix = U₁ from rfl) ▸ hW' ▸ h.mul_unitary hW₁' hW₂'⟩

/-- **A decodable code satisfies the error-correction conditions**
(Gottesman, Theorem 2.7, p. 36, necessity): if some quantum channel decodes the isometry `U`
against `𝓔`, then the range of `U` corrects `𝓔`. -/
theorem IsQECC.corrects {U : Matrix n k ℂ} (hU : Uᴴ * U = 1) (h : IsQECC U 𝓔) :
    QCode.Corrects (LinearMap.range U.mulVecLin) 𝓔 := by
  rw [QCode.corrects_range_iff hU]
  obtain ⟨D, hD⟩ := h
  intro E hE F hF
  choose a ha using hD.exists_scalar hE
  choose b hb using hD.exists_scalar hF
  refine ⟨∑ j, star (a j) * b j, ?_⟩
  rw [hD.isTP.conjTranspose_mul_mul_eq_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ha, hb]
  simp [smul_smul, mul_comm]

end Bridges
