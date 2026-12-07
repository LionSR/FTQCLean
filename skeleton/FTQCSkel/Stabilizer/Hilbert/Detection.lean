/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Bounds
import FTQCLean.Quantum.Code.Singleton
import FTQCSkel.Stabilizer.Distance
import FTQCSkel.Stabilizer.Hilbert.PauliBridge
import FTQCSkel.Stabilizer.Hilbert.Sectors

/-!
# Error detection and correction by stabilizer codes

The conditions of the general theory of quantum codes, applied to the code space of a
stabilizer `S` and to Pauli errors, are the combinatorial conditions of
`FTQCSkel.Stabilizer.Distance`: a Pauli operator is detectable exactly when it is outside the
normalizer `N(S)` or in `S` up to phase. Consequently the distance of the code space is the
distance of the stabilizer, the two notions of degeneracy agree, and the quantum Singleton
bound takes its stabilizer form.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 3.3 (Theorems 3.4 and 3.5, Notation 3.8, Proposition 3.6), pp. 50-51, and
Section 7.3 (Theorem 7.3), p. 112.

## Main statements

* `StabCode.toMatrix_mem_detectable_iff`: detectability of one Pauli operator (Theorem 3.4).
* `StabCode.detects_codeSpace_iff`, `StabCode.corrects_codeSpace_iff`: Theorems 3.4 and 3.5.
* `StabCode.distGE_codeSpace_iff`, `StabCode.distance_codeSpace`: the distance of the code
  space is the distance of the stabilizer.
* `StabCode.hasParams_codeSpace`: a stabilizer with `k` encoded qubits and distance at least
  `d` gives an `((n, 2 ^ k, d))` code (Notation 3.8).
* `StabCode.isDegenerate_codeSpace_iff`: degeneracy for a set of Pauli errors
  (Proposition 3.6, corrected).
* `StabCode.singleton_bound`: `k + 2 (d - 1) ≤ n` for `k ≥ 1` (Theorem 7.3).
-/

open Matrix Module

namespace StabCode

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}

-- SKEL unit=stab.detection size=L route=three cases. If `P ∉ S.normalizer` then `P` maps the
--   code space into another syndrome space (`IsGeneratedBy.syndromeSpace_syndrome`,
--   `conj_eq_self_iff`), orthogonal to it (`star_dotProduct_eq_zero_of_mem_syndromeSpace`), so
--   the constant is `0`. If the class of `P` is in `S.hat` then `P` is a phase times an element
--   of `S` (`toSymp_mem_hat_iff`) and acts as that phase. If `P ∈ S.normalizer` is detectable
--   with constant `c`, then `P` preserves the code space (`toMatrix_mulVec_mem_codeSpace`), so
--   it acts on it as `c`, with `c ^ 4 = 1`; hence `scalar a * P` fixes the code space for some
--   `a` and lies in `S` by `pauliStabilizer_codeSpace`
/-- A Pauli operator is detectable by the code of a stabilizer `S` exactly when it is outside
the normalizer `N(S)` or an element of `S` up to phase (Gottesman, Theorem 3.4, p. 50). -/
theorem toMatrix_mem_detectable_iff {P : Pauli ι} :
    toMatrix P ∈ QCode.detectable S.codeSpace ↔ (P ∈ S.normalizer → P.toSymp ∈ S.hat) := by
  sorry

/-- The code of a stabilizer detects a set of Pauli errors exactly when the stabilizer detects
it in the combinatorial sense (Gottesman, Theorem 3.4, p. 50). -/
theorem detects_codeSpace_iff {𝓔 : Set (Pauli ι)} :
    QCode.Detects S.codeSpace (toMatrix '' 𝓔) ↔ S.DetectsPaulis 𝓔 := by
  rw [QCode.detects_iff, Set.forall_mem_image]
  exact forall₂_congr fun E _ => toMatrix_mem_detectable_iff

/-- The code of a stabilizer corrects a set of Pauli errors exactly when the stabilizer corrects
it in the combinatorial sense: no product `E⁻¹ * F` of two of the errors lies in the normalizer
without being an element of the stabilizer up to phase (Gottesman, Theorem 3.5, p. 51). -/
theorem corrects_codeSpace_iff {𝓔 : Set (Pauli ι)} :
    QCode.Corrects S.codeSpace (toMatrix '' 𝓔) ↔ S.CorrectsPaulis 𝓔 := by
  constructor
  · intro h E hE F hF
    have h1 := h _ ⟨E, hE, rfl⟩ _ ⟨F, hF, rfl⟩
    rw [conjTranspose_toMatrix, ← map_mul] at h1
    exact toMatrix_mem_detectable_iff.1 h1
  · rintro h _ ⟨E, hE, rfl⟩ _ ⟨F, hF, rfl⟩
    rw [conjTranspose_toMatrix, ← map_mul]
    exact toMatrix_mem_detectable_iff.2 (h E hE F hF)

/-- The code space of a stabilizer has distance at least `d` exactly when the stabilizer has
(Gottesman, Theorem 3.4, p. 50). -/
theorem distGE_codeSpace_iff {d : ℕ} :
    QCode.DistGE (X := fun _ : ι => F2) S.codeSpace d ↔ S.DistGE d := by
  rw [QCode.distGE_iff_pauli]
  exact forall_congr' fun P => ⟨fun h hP hw => toMatrix_mem_detectable_iff.1 (h hw) hP,
    fun h hw => toMatrix_mem_detectable_iff.2 fun hP => h hP hw⟩

/-- The distance of the code space of a stabilizer is the distance of the stabilizer: the least
weight of an element of `N(S)` that is not in `S` up to phase (Gottesman, Theorem 3.4,
p. 50). Both are `⊤` when no qubit is encoded. -/
theorem distance_codeSpace (S : StabCode ι) :
    QCode.distance (X := fun _ : ι => F2) S.codeSpace = S.distance := by
  refine le_antisymm (ENat.forall_natCast_le_iff_le.1 fun d hd => ?_)
    (ENat.forall_natCast_le_iff_le.1 fun d hd => ?_)
  · exact le_distance_iff.2 (distGE_codeSpace_iff.1 (QCode.le_distance_iff.1 hd))
  · exact QCode.le_distance_iff.2 (distGE_codeSpace_iff.2 (le_distance_iff.1 hd))

/-- A stabilizer on `n` qubits with `k` encoded qubits and distance at least `d` gives an
`((n, 2 ^ k, d))` code, which the book writes `[[n, k, d]]` (Gottesman, Notation 3.8, p. 51). -/
theorem hasParams_codeSpace {d : ℕ} (h : S.DistGE d) :
    QCode.HasParams (X := fun _ : ι => F2) S.codeSpace (2 ^ S.numLogical) d :=
  ⟨S.finrank_codeSpace, distGE_codeSpace_iff.2 h⟩

-- SKEL unit=stab.detection size=L route=if `(E⁻¹ * F).toSymp ∈ S.hat` then
--   `toMatrix F - c • toMatrix E` vanishes on the code space for a phase `c`, and is not zero
--   when the classes differ (`linearIndependent_toMatrix_herm`). Conversely let a nonzero
--   combination `∑ c_E • toMatrix E` vanish on the code space and suppose that the classes of
--   the `E` involved are pairwise different modulo `S.hat`; then the operators
--   `toMatrix E * S.projector` are pairwise orthogonal for the trace inner product (use
--   `projector_eq_projMatrix`, the definition of `projector` and `Pauli.trace_toMatrix`: the
--   trace of `toMatrix (E⁻¹ * F * M)` vanishes for `M ∈ S` unless the class of `E⁻¹ * F` is
--   in `S.hat`), so all coefficients vanish
/-- The code of a stabilizer is degenerate for a set of Pauli errors exactly when two errors
of the set with different classes differ by an element of the stabilizer up to phase
(Gottesman, Proposition 3.6, p. 51).

**Book erratum:** the book asserts that a stabilizer code is degenerate for a set of Pauli
errors as soon as the set is linearly dependent on the code, and treats any set of Pauli
operators as linearly independent. Two members of the set that differ by a phase are linearly
dependent without degeneracy; the criterion compares errors of different classes. -/
theorem isDegenerate_codeSpace_iff {𝓔 : Set (Pauli ι)} :
    QCode.IsDegenerate S.codeSpace (toMatrix '' 𝓔) ↔
      ∃ E ∈ 𝓔, ∃ F ∈ 𝓔, E.toSymp ≠ F.toSymp ∧ (E⁻¹ * F).toSymp ∈ S.hat := by
  sorry

-- SKEL unit=stab.detection size=S route=`QCode.IsDegenerateFor` is `QCode.IsDegenerate` on
--   `siteErrors`, the span of the Pauli matrices of weight at most `t`
--   (`Pauli.span_toMatrix_weight_le`, `QCode.isDegenerate_span_iff`); then
--   `isDegenerate_codeSpace_iff` and `isDegenerateFor_iff`
/-- The code of a stabilizer is degenerate for the errors on at most `t` qubits exactly when
the stabilizer has a nonidentity element of weight at most `2 t`
(Gottesman, Proposition 3.6, p. 51). -/
theorem isDegenerateFor_codeSpace_iff {t : ℕ} :
    QCode.IsDegenerateFor (X := fun _ : ι => F2) S.codeSpace t ↔ S.IsDegenerateFor t := by
  sorry

omit [DecidableEq ι] in
/-- The quantum Singleton bound for stabilizers: a stabilizer on `n` qubits with `k ≥ 1`
encoded qubits and distance at least `δ + 1` satisfies `k + 2 δ ≤ n` (Gottesman, Theorem 7.3,
p. 112, for stabilizer codes on qubits). -/
theorem singleton_bound {δ : ℕ} (hk : 1 ≤ S.numLogical) (h : S.DistGE (δ + 1)) :
    S.numLogical + 2 * δ ≤ Fintype.card ι := by
  classical
  exact QCode.singleton_bound_pow (α := F2) (by rw [ZMod.card]) hk
    (by rw [S.finrank_codeSpace, ZMod.card]) (distGE_codeSpace_iff.2 h)

end StabCode
