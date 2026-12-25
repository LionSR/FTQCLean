/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.StarDotProduct
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Quantum codes: detectable errors and the error-correction conditions

A quantum code is a subspace `Q` of the state space `n → ℂ`. An operator `E` is *detectable*
by `Q` when its sesquilinear form on `Q` is a multiple of the inner product:
`⟨ψ, E φ⟩ = c ⟨ψ, φ⟩` for all `ψ, φ` in `Q`, with `c` not depending on the vectors. The
detectable operators form a subspace `QCode.detectable Q` of the space of all operators.

A set `𝓔` of errors, each a matrix from the state space to a possibly different space, is
*corrected* by `Q` when `Eᴴ F` is detectable for all `E, F` in `𝓔`. This is the
Knill–Laflamme condition; it is the working definition of "`Q` corrects `𝓔`" at the level of
Hilbert spaces. That it is equivalent to the existence of a recovery operation is Theorem 2.7,
the theorem `isQECC_iff_corrects`.

Both notions depend only on the linear span of the error set, and this file proves it.

Source: Gottesman, Sections 2.4.3, 2.5.2 and 2.5.5: Theorem 2.4 (p. 33) at the level of the
conditions, equation (2.59) of Theorem 2.7 (p. 36), Definition 2.7 (p. 39).

## Main definitions

* `QCode n`: a quantum code on the basis type `n`, a subspace of `n → ℂ`.
* `QCode.detectable Q`: the subspace of detectable operators (Definition 2.7).
* `QCode.Detects Q 𝓔`: every member of `𝓔` is detectable.
* `QCode.Corrects Q 𝓔`: the error-correction conditions for the error set `𝓔`.

## Main statements

* `QCode.corrects_span_iff`: `Q` corrects the span of `𝓔` exactly when it corrects `𝓔`.
* `QCode.detects_span_iff`: the same for detection.
* `QCode.corrects_iff_forall_exists`: the conditions in the form of equation (2.59).
* `QCode.Corrects.detects_conjTranspose_mul`: the conditions say `𝓔ᴴ 𝓔 ⊆ D(Q)`.
* `QCode.detectable_antitone`, `QCode.Corrects.anti`: a subcode detects and corrects at least
  as much.
* `QCode.Corrects.map_isometry`: the conditions are preserved by an isometry of the code.
-/

open Matrix

/-- A quantum code on the basis type `n`: a subspace of the state space `n → ℂ`. For a code on
a register use `QCode (∀ i, X i)`; for a code on the qubits `ι` use `QCode (ι → ZMod 2)`.

Functions on codes live in the namespace `QCode` and are applied in prefix form, as in
`QCode.detectable Q`, so that they also apply to a subspace that was not declared as a code. -/
abbrev QCode (n : Type*) := Submodule ℂ (n → ℂ)

namespace QCode

variable {m n : Type*} [Fintype n]

/-- The detectable operators of the code `Q` (Gottesman, Definition 2.7, p. 39): the operators
`E` whose sesquilinear form on `Q` is a multiple of the inner product, `⟨ψ, E φ⟩ = c ⟨ψ, φ⟩`
for all `ψ, φ` in `Q`. They form a subspace of the space of operators, which is why the set of
detectable errors of a code is unique while a maximal set of correctable errors is not. -/
def detectable (Q : QCode n) : Submodule ℂ (Matrix n n ℂ) where
  carrier := {E | ∃ c : ℂ, ∀ ψ ∈ Q, ∀ φ ∈ Q, star ψ ⬝ᵥ (E *ᵥ φ) = c * (star ψ ⬝ᵥ φ)}
  add_mem' := by
    rintro E F ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, fun ψ hψ φ hφ ↦ ?_⟩
    rw [add_mulVec, dotProduct_add, hc ψ hψ φ hφ, hd ψ hψ φ hφ, add_mul]
  zero_mem' := ⟨0, fun ψ _ φ _ ↦ by simp⟩
  smul_mem' := by
    rintro a E ⟨c, hc⟩
    refine ⟨a * c, fun ψ hψ φ hφ ↦ ?_⟩
    rw [smul_mulVec, dotProduct_smul, hc ψ hψ φ hφ, smul_eq_mul, mul_assoc]

theorem mem_detectable_iff {Q : QCode n} {E : Matrix n n ℂ} :
    E ∈ detectable Q ↔
      ∃ c : ℂ, ∀ ψ ∈ Q, ∀ φ ∈ Q, star ψ ⬝ᵥ (E *ᵥ φ) = c * (star ψ ⬝ᵥ φ) :=
  Iff.rfl

/-- The identity is detectable. -/
theorem one_mem_detectable [DecidableEq n] (Q : QCode n) : (1 : Matrix n n ℂ) ∈ detectable Q :=
  ⟨1, fun ψ _ φ _ ↦ by simp⟩

/-- The adjoint of a detectable operator is detectable. -/
theorem conjTranspose_mem_detectable {Q : QCode n} {E : Matrix n n ℂ}
    (hE : E ∈ detectable Q) : Eᴴ ∈ detectable Q := by
  obtain ⟨c, hc⟩ := hE
  refine ⟨star c, fun ψ hψ φ hφ ↦ ?_⟩
  rw [star_dotProduct_conjTranspose_mulVec_eq, star_dotProduct, hc φ hφ ψ hψ, star_mul',
    ← star_dotProduct]

/-- A subcode detects at least as much. -/
theorem detectable_antitone {Q Q' : QCode n} (h : Q ≤ Q') : detectable Q' ≤ detectable Q :=
  fun _ ⟨c, hc⟩ ↦ ⟨c, fun ψ hψ φ hφ ↦ hc ψ (h hψ) φ (h hφ)⟩

/-- The zero code detects every operator. -/
@[simp]
theorem detectable_bot : detectable (⊥ : QCode n) = ⊤ := by
  refine eq_top_iff.mpr fun E _ ↦ ⟨0, fun ψ hψ φ _ ↦ ?_⟩
  rw [(Submodule.mem_bot ℂ).mp hψ]
  simp

/-- **Polarization.** An operator is detectable as soon as its quadratic form on the code is
a multiple of the squared length: `⟨ψ, E ψ⟩ = c ⟨ψ, ψ⟩` for all `ψ` in `Q`
(Gottesman, Section 2.5.6, p. 40, the remark after Proposition 2.11: `E` is detectable exactly
when its expectation value does not depend on the codeword). -/
theorem mem_detectable_iff_diag {Q : QCode n} {E : Matrix n n ℂ} :
    E ∈ detectable Q ↔ ∃ c : ℂ, ∀ ψ ∈ Q, star ψ ⬝ᵥ (E *ᵥ ψ) = c * (star ψ ⬝ᵥ ψ) :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun ψ hψ ↦ hc ψ hψ ψ hψ⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, star_dotProduct_mulVec_eq_of_diag hc⟩⟩

/-- The code `Q` detects the set `𝓔` of errors: every member of `𝓔` is a detectable operator
(Gottesman, Definition 2.6 and Theorem 2.9, p. 38, in the form of equation (2.67)). The form
of Definition 2.6 with the projector onto the code is `QCode.mem_detectable_iff_projMatrix`. -/
def Detects (Q : QCode n) (𝓔 : Set (Matrix n n ℂ)) : Prop :=
  𝓔 ⊆ detectable Q

theorem detects_iff {Q : QCode n} {𝓔 : Set (Matrix n n ℂ)} :
    Detects Q 𝓔 ↔ ∀ E ∈ 𝓔, E ∈ detectable Q :=
  Iff.rfl

/-- Detection depends only on the span of the error set. -/
@[simp]
theorem detects_span_iff {Q : QCode n} {𝓔 : Set (Matrix n n ℂ)} :
    Detects Q (Submodule.span ℂ 𝓔 : Set (Matrix n n ℂ)) ↔ Detects Q 𝓔 :=
  Submodule.span_le

theorem Detects.mono {Q : QCode n} {𝓔 𝓕 : Set (Matrix n n ℂ)} (h : Detects Q 𝓕)
    (hsub : 𝓔 ⊆ 𝓕) : Detects Q 𝓔 :=
  hsub.trans h

variable [Fintype m]

/-- The quantum error-correction conditions (Gottesman, Theorem 2.7, p. 36, equation (2.59),
and Section 2.5.5, p. 39): the code `Q` corrects the set `𝓔` of errors when `Eᴴ F` is
detectable for all `E, F` in `𝓔`, that is, `⟨ψ, Eᴴ F φ⟩ = C(E, F) ⟨ψ, φ⟩` on `Q` with
`C(E, F)` not depending on the vectors. Errors are matrices from the state space `n → ℂ` to a
space `m → ℂ` that may differ from it, as for erasure errors.

This is the working definition of "corrects" at the level of Hilbert spaces. The definition
through a recovery operation (Definition 2.1) is `IsQECC`, and Theorem 2.7 identifies the
two. -/
def Corrects (Q : QCode n) (𝓔 : Set (Matrix m n ℂ)) : Prop :=
  ∀ E ∈ 𝓔, ∀ F ∈ 𝓔, Eᴴ * F ∈ detectable Q

/-- The conditions in the form of equation (2.59): for every pair of errors there is a
constant `C` with `⟨E ψ, F φ⟩ = C ⟨ψ, φ⟩` for all codewords. -/
theorem corrects_iff_forall_exists {Q : QCode n} {𝓔 : Set (Matrix m n ℂ)} :
    Corrects Q 𝓔 ↔ ∀ E ∈ 𝓔, ∀ F ∈ 𝓔, ∃ C : ℂ, ∀ ψ ∈ Q, ∀ φ ∈ Q,
      star (E *ᵥ ψ) ⬝ᵥ (F *ᵥ φ) = C * (star ψ ⬝ᵥ φ) := by
  simp only [Corrects, mem_detectable_iff, star_mulVec_dotProduct_mulVec]

theorem Corrects.mono {Q : QCode n} {𝓔 𝓕 : Set (Matrix m n ℂ)} (h : Corrects Q 𝓕)
    (hsub : 𝓔 ⊆ 𝓕) : Corrects Q 𝓔 :=
  fun E hE F hF ↦ h E (hsub hE) F (hsub hF)

/-- A subcode corrects at least as much. -/
theorem Corrects.anti {Q Q' : QCode n} {𝓔 : Set (Matrix m n ℂ)} (h : Corrects Q' 𝓔)
    (hQ : Q ≤ Q') : Corrects Q 𝓔 :=
  fun E hE F hF ↦ detectable_antitone hQ (h E hE F hF)

/-- The zero code corrects every set of errors. -/
theorem corrects_bot (𝓔 : Set (Matrix m n ℂ)) : Corrects (⊥ : QCode n) 𝓔 :=
  fun _ _ _ _ ↦ by simp

omit [Fintype n] in
/-- A subspace of operators that contains `Eᴴ F` for `E`, `F` in generating sets contains it
for `E`, `F` in their spans. -/
theorem conjTranspose_mul_mem_of_mem_span {D : Submodule ℂ (Matrix n n ℂ)}
    {𝓔 𝓕 : Set (Matrix m n ℂ)} (h : ∀ E ∈ 𝓔, ∀ F ∈ 𝓕, Eᴴ * F ∈ D) {E F : Matrix m n ℂ}
    (hE : E ∈ Submodule.span ℂ 𝓔) (hF : F ∈ Submodule.span ℂ 𝓕) : Eᴴ * F ∈ D := by
  induction hE using Submodule.span_induction with
  | mem E hE =>
    induction hF using Submodule.span_induction with
    | mem F hF => exact h E hE F hF
    | zero => simp
    | add F₁ F₂ _ _ h₁ h₂ => rw [Matrix.mul_add]; exact add_mem h₁ h₂
    | smul c F _ hF => rw [Matrix.mul_smul]; exact D.smul_mem c hF
  | zero => simp
  | add E₁ E₂ _ _ h₁ h₂ => rw [conjTranspose_add, Matrix.add_mul]; exact add_mem h₁ h₂
  | smul c E _ hE => rw [conjTranspose_smul, Matrix.smul_mul]; exact D.smul_mem _ hE

/-- **Linearity of quantum error correction**, at the level of the conditions
(Gottesman, Theorem 2.4, p. 33): a code corrects the linear span of a set of errors exactly
when it corrects the set. The statement with one recovery operation for the whole span is
`IsQECCWith.span`. -/
@[simp]
theorem corrects_span_iff {Q : QCode n} {𝓔 : Set (Matrix m n ℂ)} :
    Corrects Q (Submodule.span ℂ 𝓔 : Set (Matrix m n ℂ)) ↔ Corrects Q 𝓔 :=
  ⟨fun h ↦ h.mono Submodule.subset_span,
    fun h _ hE _ hF ↦ conjTranspose_mul_mem_of_mem_span h hE hF⟩

/-- If `Q` corrects a set of errors, it corrects every set of errors in its span. In
particular a code that corrects a spanning set of a space of errors corrects the whole space
(Gottesman, Corollary 2.5, p. 33, in the form that does not mention Pauli operators). -/
theorem Corrects.of_subset_span {Q : QCode n} {𝓔 𝓕 : Set (Matrix m n ℂ)} (h : Corrects Q 𝓔)
    (hsub : 𝓕 ⊆ Submodule.span ℂ 𝓔) : Corrects Q 𝓕 :=
  (corrects_span_iff.mpr h).mono hsub

/-- The error-correction conditions say that the products `Eᴴ F` of pairs of correctable
errors are detectable (Gottesman, Section 2.5.5, p. 39). -/
theorem Corrects.detects_conjTranspose_mul {Q : QCode n} {𝓔 : Set (Matrix m n ℂ)} :
    Corrects Q 𝓔 ↔ Detects Q {G | ∃ E ∈ 𝓔, ∃ F ∈ 𝓔, G = Eᴴ * F} := by
  constructor
  · rintro h _ ⟨E, hE, F, hF, rfl⟩
    exact h E hE F hF
  · exact fun h E hE F hF ↦ h ⟨E, hE, F, hF, rfl⟩

/-- Moving a code by an isometry `W` and each error `E` to `E Wᴴ` does not change the
error-correction conditions. -/
theorem corrects_map_isometry_iff {n' : Type*} [Fintype n'] [DecidableEq n] {Q : QCode n}
    {𝓔 : Set (Matrix m n ℂ)} {W : Matrix n' n ℂ} (hW : Wᴴ * W = 1) :
    Corrects (Q.map W.mulVecLin) ((· * Wᴴ) '' 𝓔) ↔ Corrects Q 𝓔 := by
  have hmul : ∀ (E : Matrix m n ℂ) (ψ : n → ℂ), (E * Wᴴ) *ᵥ (W *ᵥ ψ) = E *ᵥ ψ := fun E ψ ↦ by
    rw [mulVec_mulVec, Matrix.mul_assoc, hW, Matrix.mul_one]
  have hform : ∀ (E F : Matrix m n ℂ) (ψ φ : n → ℂ),
      star ((E * Wᴴ) *ᵥ W.mulVecLin ψ) ⬝ᵥ ((F * Wᴴ) *ᵥ W.mulVecLin φ) =
        star (E *ᵥ ψ) ⬝ᵥ (F *ᵥ φ) := fun E F ψ φ ↦ by
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hmul, hmul]
  have hinner : ∀ ψ φ : n → ℂ, star (W.mulVecLin ψ) ⬝ᵥ W.mulVecLin φ = star ψ ⬝ᵥ φ :=
    star_mulVec_dotProduct_mulVec_of_isometry hW
  rw [corrects_iff_forall_exists, corrects_iff_forall_exists]
  constructor
  · intro h E hE F hF
    obtain ⟨C, hC⟩ := h _ ⟨E, hE, rfl⟩ _ ⟨F, hF, rfl⟩
    refine ⟨C, fun ψ hψ φ hφ ↦ ?_⟩
    simpa only [hform, hinner] using hC _ ⟨ψ, hψ, rfl⟩ _ ⟨φ, hφ, rfl⟩
  · rintro h _ ⟨E, hE, rfl⟩ _ ⟨F, hF, rfl⟩
    obtain ⟨C, hC⟩ := h E hE F hF
    refine ⟨C, ?_⟩
    rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨φ, hφ, rfl⟩
    rw [hform, hinner]
    exact hC ψ hψ φ hφ

/-- If `Q` corrects `𝓔`, then the image of `Q` under an isometry `W` corrects the errors
`E Wᴴ` for `E` in `𝓔`. -/
theorem Corrects.map_isometry {n' : Type*} [Fintype n'] [DecidableEq n] {Q : QCode n}
    {𝓔 : Set (Matrix m n ℂ)} (h : Corrects Q 𝓔) {W : Matrix n' n ℂ} (hW : Wᴴ * W = 1) :
    Corrects (Q.map W.mulVecLin) ((· * Wᴴ) '' 𝓔) :=
  (corrects_map_isometry_iff hW).mpr h

/-- A code that corrects a set of errors containing the identity detects the set. -/
theorem Corrects.detects [DecidableEq n] {Q : QCode n} {𝓔 : Set (Matrix n n ℂ)}
    (h : Corrects Q 𝓔) (h1 : (1 : Matrix n n ℂ) ∈ 𝓔) : Detects Q 𝓔 :=
  fun E hE ↦ by simpa using h 1 h1 E hE

end QCode
