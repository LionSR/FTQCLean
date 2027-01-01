/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Bounds
import FTQCLean.Quantum.Code.Enumerators.Singleton
import FTQCLean.Stabilizer.Distance
import FTQCLean.Stabilizer.Hilbert.PauliBridge
import FTQCLean.Stabilizer.Hilbert.Sectors

/-!
# Error detection and correction by stabilizer codes

The conditions of the general theory of quantum codes, applied to the code space of a
stabilizer `S` and to Pauli errors, are the combinatorial conditions of
`FTQCLean.Stabilizer.Distance`: a Pauli operator is detectable exactly when it is outside the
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
open scoped ComplexOrder

namespace StabCode

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}

/-- A Pauli operator is detectable by the code of a stabilizer `S` exactly when it is outside
the normalizer `N(S)` or an element of `S` up to phase (Gottesman, Theorem 3.4, p. 50). -/
theorem toMatrix_mem_detectable_iff {P : Pauli ι} :
    toMatrix P ∈ QCode.detectable S.codeSpace ↔ (P ∈ S.normalizer → P.toSymp ∈ S.hat) :=
  S.phaseFree.toMatrix_mem_detectable_iff isPrimitive_phaseChar_toPhase phaseChar_injective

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
    QCode.DistGE (X := fun _ : ι => F2) S.codeSpace d ↔ S.DistGE d :=
  S.phaseFree.distGE_fixedSpace_iff isPrimitive_phaseChar_toPhase phaseChar_injective

/-- The distance of the code space of a stabilizer is the distance of the stabilizer: the least
weight of an element of `N(S)` that is not in `S` up to phase (Gottesman, Theorem 3.4,
p. 50). Both are `⊤` when no qubit is encoded. -/
theorem distance_codeSpace (S : StabCode ι) :
    QCode.distance (X := fun _ : ι => F2) S.codeSpace = S.distance :=
  ENat.eq_of_forall_natCast_le_iff fun _ => by
    rw [QCode.le_distance_iff, distGE_codeSpace_iff, le_distance_iff]

/-- A stabilizer on `n` qubits with `k` encoded qubits and distance at least `d` gives an
`((n, 2 ^ k, d))` code, which the book writes `[[n, k, d]]` (Gottesman, Notation 3.8, p. 51). -/
theorem hasParams_codeSpace {d : ℕ} (h : S.DistGE d) :
    QCode.HasParams (X := fun _ : ι => F2) S.codeSpace (2 ^ S.numLogical) d :=
  ⟨S.finrank_codeSpace, distGE_codeSpace_iff.2 h⟩

/-- The projector onto the code space sees only the phase part of a Pauli operator `P` that is
trivial or outside the stabilizer up to phase: `2 ^ n tr (P Π) = (dim Q) tr P`. -/
theorem trace_toMatrix_mul_projector {P : Pauli ι} (hP : P.toSymp ∈ S.hat → P.toSymp = 0) :
    2 ^ Fintype.card ι * (toMatrix P * S.projector).trace =
      finrank ℂ S.codeSpace * (toMatrix P).trace := by
  classical
  by_cases h0 : P.toSymp = 0
  · have hsc : toMatrix P = phaseChar P.phase • 1 := by
      conv_lhs => rw [GenPauli.eq_scalar_mul_ofSymp P, h0]
      rw [map_mul, GenPauli.toMatrix_scalar,
        show (ofSymp 0 : Pauli ι) = 1 from rfl, map_one, Matrix.mul_one]
    rw [hsc, Matrix.smul_mul, Matrix.one_mul, S.projector_eq_projMatrix, Matrix.trace_smul,
      Submodule.trace_projMatrix, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun, ZMod.card,
      smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  · rw [Pauli.trace_toMatrix, ite_eq_right h0, mul_zero, projector, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_zero, smul_zero, mul_zero]
    intro R hR
    rw [← map_mul, Pauli.trace_toMatrix, ite_eq_right]
    rw [GenPauli.toSymp_mul]
    exact fun h => h0 (hP (eq_neg_of_add_eq_zero_left h ▸
      neg_mem (toSymp_mem_hat (Finset.mem_filter.1 hR).2)))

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
  classical
  constructor
  · rintro ⟨A, hA, hA0, hAQ⟩
    by_contra hcontra
    push Not at hcontra
    have hproj : A * S.projector = 0 := by
      apply Matrix.mulVecLin_injective
      refine LinearMap.ext fun ψ => ?_
      simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec,
        S.projector_eq_projMatrix]
      exact hAQ _ (S.codeSpace.projMatrix_mulVec_mem ψ)
    have hdim : (finrank ℂ S.codeSpace : ℂ) ≠ 0 := by
      rw [S.finrank_codeSpace]
      exact_mod_cast (pow_pos two_pos S.numLogical).ne'
    -- `A` is orthogonal to every error of the set
    have horth : ∀ E ∈ 𝓔, ((toMatrix E)ᴴ * A).trace = 0 := by
      intro E hE
      have h : ∀ B ∈ Submodule.span ℂ (toMatrix '' 𝓔),
          2 ^ Fintype.card ι * ((toMatrix E)ᴴ * (B * S.projector)).trace =
            finrank ℂ S.codeSpace * ((toMatrix E)ᴴ * B).trace := by
        intro B hB
        induction hB using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨F, hF, rfl⟩ := h
          rw [← Matrix.mul_assoc, conjTranspose_toMatrix, ← map_mul]
          refine trace_toMatrix_mul_projector fun h => ?_
          by_contra hne
          refine hcontra E hE F hF (fun hEF => hne ?_) h
          rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, hEF, neg_add_cancel]
        | zero => simp
        | add _ _ _ _ h₁ h₂ =>
          simp only [Matrix.add_mul, Matrix.trace_add, mul_add, h₁, h₂]
        | smul a _ _ h =>
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
            mul_left_comm _ a, h]
      have := h A hA
      rw [hproj, Matrix.mul_zero, Matrix.trace_zero, mul_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hdim
    have hself : ∀ B ∈ Submodule.span ℂ (toMatrix '' 𝓔), (Bᴴ * A).trace = 0 := by
      intro B hB
      induction hB using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨E, hE, rfl⟩ := h
        exact horth E hE
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [conjTranspose_add, Matrix.add_mul, trace_add, h₁, h₂, add_zero]
      | smul a _ _ h => rw [conjTranspose_smul, Matrix.smul_mul, trace_smul, h, smul_zero]
    exact hA0 (trace_conjTranspose_mul_self_eq_zero_iff.1 (hself A hA))
  · rintro ⟨E, hE, F, hF, hne, hhat⟩
    obtain ⟨a, ha⟩ := toSymp_mem_hat_iff.1 hhat
    refine ⟨toMatrix E - Complex.I ^ a.val • toMatrix F, ?_, ?_, ?_⟩
    · exact sub_mem (Submodule.subset_span ⟨E, hE, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, hF, rfl⟩))
    · intro h0
      have heq : toMatrix E = Complex.I ^ a.val • toMatrix F := sub_eq_zero.1 h0
      have htr := congrArg (fun M => ((toMatrix E)ᴴ * M).trace) heq
      rw [conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one, Matrix.trace_one,
        Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, ← map_mul, Pauli.trace_toMatrix, ite_eq_right] at htr
      · rw [mul_zero] at htr
        exact pow_ne_zero _ two_ne_zero htr
      · intro hsymp
        rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv] at hsymp
        exact hne (neg_add_eq_zero.1 hsymp)
    · intro ψ hψ
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero]
      have h1 : toMatrix (scalar a * (E⁻¹ * F)) *ᵥ ψ = ψ := hψ _ ha
      have h2 := congrArg (toMatrix E *ᵥ ·) h1
      rw [Matrix.mulVec_mulVec, ← map_mul, ← mul_assoc, ← GenPauli.scalar_mul_comm a E,
        mul_assoc, mul_inv_cancel_left, map_mul, toMatrix_scalar, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_mulVec] at h2
      exact h2.symm

/-- The code of a stabilizer is degenerate for the errors on at most `t` qubits exactly when
the stabilizer has a nonidentity element of weight at most `2 t`
(Gottesman, Proposition 3.6, p. 51). -/
theorem isDegenerateFor_codeSpace_iff {t : ℕ} :
    QCode.IsDegenerateFor (X := fun _ : ι => F2) S.codeSpace t ↔ S.IsDegenerateFor t := by
  rw [QCode.IsDegenerateFor, ← Pauli.span_toMatrix_weight_le, QCode.isDegenerate_span_iff,
    isDegenerate_codeSpace_iff, isDegenerateFor_iff]
  exact ⟨fun ⟨E, hE, F, hF, hne, hhat⟩ => ⟨E, F, hE, hF, hne, hhat⟩,
    fun ⟨E, F, hE, hF, hne, hhat⟩ => ⟨E, hE, F, hF, hne, hhat⟩⟩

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
