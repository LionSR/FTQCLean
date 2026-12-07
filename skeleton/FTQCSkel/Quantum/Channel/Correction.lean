/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Quantum.Channel.KrausFamily
import FTQCSkel.Quantum.Code.Conditions
import FTQCSkel.Quantum.Code.Encoder

/-!
# Error correction by a decoding operation

The operational definition of a quantum error-correcting code: an encoder `U` and a set `𝓔`
of errors form a code when some quantum channel `D`, the decoder, undoes every error of `𝓔`
on every encoded state, up to a factor. This file states the definition, its first
consequences, and the theorem that it is equivalent to the error-correction conditions
`QCode.Corrects` on the range of the encoder, which are the working definition elsewhere.

The basis types are in `Type` here, as for `KrausFamily`.

Source: Gottesman, Section 2.3, Definition 2.1 (p. 31), Propositions 2.2 and 2.3
(pp. 31-32); Section 2.4, Theorem 2.4 and Corollary 2.5 (p. 33); Section 2.5, Theorem 2.7
(p. 36).

## Main definitions

* `IsQECCWith U D 𝓔`: the channel `D` decodes the encoder `U` against the errors `𝓔`.
* `IsQECC U 𝓔`: some channel does.

## Main statements

* `IsQECCWith.exists_scalar`, `IsQECCWith.exists_const`, `IsQECCWith.map_conj`:
  Proposition 2.2: the factor does not depend on the encoded state.
* `isQECC_congr_range`: Proposition 2.3: the property depends only on the range of the
  encoder.
* `IsQECCWith.span`, `isQECCWith_span_iff`, `IsQECCWith.of_subset_span`: Theorem 2.4 and
  Corollary 2.5: a decoder for a set of errors decodes their span.
* `IsQECCWith.map_map_eq`: a decoder for `𝓔` inverts, on encoded states, every channel whose
  Kraus operators lie in the span of `𝓔`.
* `isQECC_iff_corrects`: Theorem 2.7: a decoder exists if and only if the error-correction
  conditions hold.
-/

open Matrix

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

-- SKEL unit=quantum.decoding size=M route=fix `ψ`; pairing the defining identity with a
--   vector `φ` orthogonal to `ψ` shows `∑ j, |star φ ⬝ᵥ (D.op j * E * U) *ᵥ ψ|² = 0`, so each
--   `(D.op j * E * U) *ᵥ ψ` is orthogonal to the orthogonal complement of `ψ`, hence a
--   multiple of `ψ`; conclude with `Matrix.exists_eq_smul_one_of_forall_exists_smul`
/-- **The decoder acts by scalars** (Gottesman, Proposition 2.2, p. 31, in terms of Kraus
operators): if `D` decodes `U` against `𝓔`, then every Kraus operator of `D`, composed with
an error of `𝓔` and the encoder, is a multiple of the identity of the logical system. In the
purified picture of the book, this says that the state of the ancilla after decoding does not
depend on the encoded state. -/
theorem IsQECCWith.exists_scalar [DecidableEq k] (h : IsQECCWith U D 𝓔) {E : Matrix m n ℂ}
    (hE : E ∈ 𝓔) (j : D.Index) : ∃ a : ℂ, D.op j * E * U = a • (1 : Matrix k k ℂ) := by
  sorry

-- SKEL unit=quantum.decoding size=S route=by `IsQECCWith.exists_scalar` choose `a j` with
--   `D.op j * E * U = a j • 1`; then the left side is `∑ j, a j * star (a j)` times the
--   projector onto `ψ`, by `KrausFamily.map_apply` and `Matrix.mul_vecMulVec`
/-- **The factor does not depend on the state** (Gottesman, Proposition 2.2, p. 31): if `D`
decodes `U` against `𝓔`, then for every error `E` of `𝓔` one factor `c` serves all vectors
`ψ` of the logical system. -/
theorem IsQECCWith.exists_const [DecidableEq k] (h : IsQECCWith U D 𝓔) {E : Matrix m n ℂ}
    (hE : E ∈ 𝓔) : ∃ c : ℂ, ∀ ψ : k → ℂ,
      D.map (vecMulVec (E *ᵥ U *ᵥ ψ) (star (E *ᵥ U *ᵥ ψ))) = c • vecMulVec ψ (star ψ) := by
  sorry

-- SKEL unit=quantum.decoding size=S route=as for `IsQECCWith.exists_const`, with
--   `D.op j * (E * U * ρ * Uᴴ * Eᴴ) * (D.op j)ᴴ = (a j * star (a j)) • ρ`
/-- The form of Proposition 2.2 for density matrices (Gottesman, p. 31): if `D` decodes `U`
against `𝓔`, then for every error `E` of `𝓔` there is a factor `c` such that `D` maps
`E U ρ Uᴴ Eᴴ` to `c • ρ` for every matrix `ρ` of the logical system. -/
theorem IsQECCWith.map_conj [DecidableEq k] (h : IsQECCWith U D 𝓔) {E : Matrix m n ℂ}
    (hE : E ∈ 𝓔) : ∃ c : ℂ, ∀ ρ : Matrix k k ℂ, D.map (E * U * ρ * Uᴴ * Eᴴ) = c • ρ := by
  sorry

-- SKEL unit=quantum.decoding size=M route=the set of `F` with every `D.op j * F * U` a
--   multiple of `1` is a submodule containing `𝓔` (`IsQECCWith.exists_scalar`), hence
--   contains the span; for such `F` the defining identity holds as in
--   `IsQECCWith.exists_const`
/-- **Linearity of error correction** (Gottesman, Theorem 2.4, p. 33): a quantum channel that
decodes `U` against a set of errors decodes `U` against every linear combination of them. -/
theorem IsQECCWith.span [DecidableEq k] (h : IsQECCWith U D 𝓔) :
    IsQECCWith U D (Submodule.span ℂ 𝓔 : Set (Matrix m n ℂ)) := by
  sorry

/-- Theorem 2.4 as an equivalence (Gottesman, p. 33): decoding a set of errors and decoding
its span are the same. -/
theorem isQECCWith_span_iff [DecidableEq k] :
    IsQECCWith U D (Submodule.span ℂ 𝓔 : Set (Matrix m n ℂ)) ↔ IsQECCWith U D 𝓔 :=
  ⟨fun h ↦ h.mono Submodule.subset_span, fun h ↦ h.span⟩

theorem isQECC_span_iff [DecidableEq k] :
    IsQECC U (Submodule.span ℂ 𝓔 : Set (Matrix m n ℂ)) ↔ IsQECC U 𝓔 :=
  exists_congr fun _ ↦ isQECCWith_span_iff

/-- **Correcting a spanning set suffices** (Gottesman, Corollary 2.5, p. 33): a decoder for
the errors `𝓔` is a decoder for every set of errors contained in their span. For a register
of qubits, the span of the Pauli errors of weight at most `t` is the space of all errors on
at most `t` qubits. -/
theorem IsQECCWith.of_subset_span [DecidableEq k] (h : IsQECCWith U D 𝓔)
    (hsub : 𝓕 ⊆ Submodule.span ℂ 𝓔) : IsQECCWith U D 𝓕 :=
  h.span.mono hsub

-- SKEL unit=quantum.decoding size=M route=by `IsQECCWith.span` and `IsQECCWith.map_conj`
--   each `D.map (N.op i * U * ρ * Uᴴ * (N.op i)ᴴ)` is `c i • ρ`, so the left side is
--   `(∑ i, c i) • ρ`; taking traces with `KrausFamily.trace_map` for `D` and `N` and
--   `Uᴴ * U = 1` gives `∑ i, c i = 1` unless the logical system is empty
/-- **A decoder inverts every channel made of correctable errors** (Gottesman, Section 2.4,
the consequence of Theorem 2.4 drawn on p. 33): if `D` decodes the isometry `U` against `𝓔`,
and `N` is a quantum channel whose Kraus operators are linear combinations of errors of `𝓔`,
then encoding, then `N`, then `D`, is the identity on the matrices of the logical system. -/
theorem IsQECCWith.map_map_eq [DecidableEq k] [DecidableEq n] (h : IsQECCWith U D 𝓔)
    (hU : Uᴴ * U = 1) {N : KrausFamily n m} (hN : N.IsTP)
    (hmem : ∀ i, N.op i ∈ Submodule.span ℂ 𝓔) (ρ : Matrix k k ℂ) :
    D.map (N.map (U * ρ * Uᴴ)) = ρ := by
  sorry

end Basic

section Bridges

variable [DecidableEq k] {𝓔 : Set (Matrix m n ℂ)}

-- SKEL unit=quantum.decoding size=M route=the two isometries have the same range, so
--   `U₂ = U₁ * W` with `W` unitary (`Encoder.exists_unitary_eq_mul`); if `D` decodes `U₁`,
--   the family of the operators `Wᴴ * D.op j` decodes `U₂`; symmetric in the two encoders
/-- **Only the code space matters** (Gottesman, Proposition 2.3, p. 32): for two isometric
encoders with the same range, one forms a quantum error-correcting code with the set `𝓔` of
errors if and only if the other does. -/
theorem isQECC_congr_range {U₁ U₂ : Matrix n k ℂ} (h₁ : U₁ᴴ * U₁ = 1) (h₂ : U₂ᴴ * U₂ = 1)
    (hr : LinearMap.range U₁.mulVecLin = LinearMap.range U₂.mulVecLin) :
    IsQECC U₁ 𝓔 ↔ IsQECC U₂ 𝓔 := by
  sorry

-- SKEL unit=quantum.decoding size=M route=by `IsQECCWith.exists_scalar` write
--   `D.op j * E * U = a E j • 1`; inserting `∑ j, (D.op j)ᴴ * D.op j = 1` gives
--   `Uᴴ * Eᴴ * F * U = (∑ j, star (a E j) * a F j) • 1`; conclude with
--   `QCode.corrects_range_iff`
/-- **A decodable code satisfies the error-correction conditions**
(Gottesman, Theorem 2.7, p. 36, necessity): if some quantum channel decodes the isometry `U`
against `𝓔`, then the range of `U` corrects `𝓔`. -/
theorem IsQECC.corrects {U : Matrix n k ℂ} (hU : Uᴴ * U = 1) (h : IsQECC U 𝓔) :
    QCode.Corrects (LinearMap.range U.mulVecLin) 𝓔 := by
  sorry

-- SKEL unit=quantum.recovery size=L route=pass to a basis `F a` of the span of `𝓔`
--   (`QCode.corrects_span_iff`); `QCode.Corrects.exists_posSemidef` gives the positive
--   semidefinite matrix `C`; diagonalize it (`Matrix.IsHermitian.exists_unitary_diagonal`) to
--   get errors `G a` with `Uᴴ * (G a)ᴴ * G b * U = (if a = b then d a else 0) • 1`; for
--   `d a > 0` the matrices `V a = (√(d a))⁻¹ • G a * U` are isometries with orthogonal ranges;
--   the decoder has the Kraus operators `(V a)ᴴ` and, for a basis vector `x₀` of the logical
--   system, the operators `single x₀ b 1 * (1 - ∑ a, V a * (V a)ᴴ)`
/-- **The error-correction conditions give a decoder**
(Gottesman, Theorem 2.7, p. 36, sufficiency): if the range of the isometry `U` corrects `𝓔`,
then some quantum channel decodes `U` against `𝓔`.

**Book ambiguity:** the statement in the book is for every encoder. When the logical system
is empty and the errors map into a nonempty system there is no trace-preserving map into
the logical system at all, so the logical system is taken nonempty here. -/
theorem QCode.Corrects.isQECC [Nonempty k] {U : Matrix n k ℂ} (hU : Uᴴ * U = 1)
    (h : QCode.Corrects (LinearMap.range U.mulVecLin) 𝓔) : IsQECC U 𝓔 := by
  sorry

/-- **The quantum error-correction conditions** (Gottesman, Theorem 2.7, p. 36): for an
isometric encoder `U` of a nonempty logical system, a decoding channel for the set `𝓔` of
errors exists if and only if for all `E`, `F` in `𝓔` the operator `Eᴴ * F` acts on the range
of `U` as a multiple of the identity, in the sense of `QCode.Corrects`. -/
theorem isQECC_iff_corrects [Nonempty k] {U : Matrix n k ℂ} (hU : Uᴴ * U = 1) :
    IsQECC U 𝓔 ↔ QCode.Corrects (LinearMap.range U.mulVecLin) 𝓔 :=
  ⟨fun h ↦ h.corrects hU, fun h ↦ h.isQECC hU⟩

/-- Theorem 2.7 for a code with a chosen encoder (Gottesman, p. 36). -/
theorem Encoder.isQECC_iff [Nonempty k] {Q : QCode n} (U : Encoder Q k) :
    IsQECC U.toMatrix 𝓔 ↔ QCode.Corrects Q 𝓔 := by
  rw [isQECC_iff_corrects U.isometry, U.range_eq]

end Bridges
