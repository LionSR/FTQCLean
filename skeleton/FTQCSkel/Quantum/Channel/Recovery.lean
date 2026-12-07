/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Quantum.Channel.Correction

/-!
# The recovery operation of a code

A code that satisfies the error-correction conditions for a set of errors has a decoder: a
quantum channel that undoes every error of the set on every encoded state. Together with the
converse this is the theorem that the operational definition of a quantum error-correcting
code and the error-correction conditions agree.

Source: Gottesman, Section 2.5, Theorem 2.7 (p. 36).

## Main statements

* `QCode.Corrects.isQECC`: Theorem 2.7, sufficiency: the conditions give a decoder.
* `isQECC_iff_corrects`: Theorem 2.7: a decoder exists if and only if the error-correction
  conditions hold.
* `Encoder.isQECC_iff`: the same for a code with a chosen encoder.
-/

open Matrix

variable {n m k : Type} [Fintype n] [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
  {𝓔 : Set (Matrix m n ℂ)}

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
