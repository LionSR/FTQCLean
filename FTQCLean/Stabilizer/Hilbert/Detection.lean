/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Bounds
import FTQCLean.Quantum.Code.Singleton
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

namespace StabCode

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}

/-- A Pauli operator is detectable by the code of a stabilizer `S` exactly when it is outside
the normalizer `N(S)` or an element of `S` up to phase (Gottesman, Theorem 3.4, p. 50). -/
theorem toMatrix_mem_detectable_iff {P : Pauli ι} :
    toMatrix P ∈ QCode.detectable S.codeSpace ↔ (P ∈ S.normalizer → P.toSymp ∈ S.hat) := by
  constructor
  · rintro ⟨c, hc⟩ hP
    have hact : ∀ φ ∈ S.codeSpace, toMatrix P *ᵥ φ = c • φ := fun φ hφ =>
      Matrix.eq_of_forall_star_dotProduct_eq (toMatrix_mulVec_mem_codeSpace hP hφ)
        (S.codeSpace.smul_mem c hφ) fun ψ hψ => by
          rw [hc ψ hψ φ hφ, dotProduct_smul, smul_eq_mul]
    obtain ⟨ψ₀, hψ₀, hψ₀_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot S.codeSpace_ne_bot
    have hsq : toMatrix (P * P) *ᵥ ψ₀ = (c * c) • ψ₀ := by
      rw [map_mul, ← Matrix.mulVec_mulVec, hact ψ₀ hψ₀, Matrix.mulVec_smul, hact ψ₀ hψ₀,
        smul_smul]
    have hcc : c * c = 1 ∨ c * c = -1 := by
      rcases Pauli.mul_self_eq_one_or P with h1 | h1
      · rw [h1, map_one, Matrix.one_mulVec] at hsq
        exact Or.inl (smul_left_injective ℂ hψ₀_ne (by dsimp only; rwa [one_smul])).symm
      · rw [h1, toMatrix_neg, map_one, Matrix.neg_mulVec, Matrix.one_mulVec] at hsq
        exact Or.inr (smul_left_injective ℂ hψ₀_ne (by dsimp only; rwa [neg_one_smul])).symm
    have hphase : ∃ a : ZMod 4, Complex.I ^ a.val * c = 1 := by
      rcases hcc with h1 | h1
      · rcases mul_self_eq_one_iff.1 h1 with rfl | rfl
        · exact ⟨0, by simp⟩
        · exact ⟨2, by rw [show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]; ring⟩
      · have hI : (c - Complex.I) * (c + Complex.I) = 0 := by
          linear_combination h1 - Complex.I_mul_I
        rcases mul_eq_zero.1 hI with h2 | h2
        · have hcI : c = Complex.I := sub_eq_zero.1 h2
          exact ⟨3, by rw [hcI, show (3 : ZMod 4).val = 3 from rfl, Complex.I_pow_three]; simp⟩
        · have hcI : c = -Complex.I := eq_neg_of_add_eq_zero_left h2
          exact ⟨1, by rw [hcI, show (1 : ZMod 4).val = 1 from rfl, pow_one]; simp⟩
    obtain ⟨a, ha⟩ := hphase
    refine toSymp_mem_hat_iff.2 ⟨a, ?_⟩
    rw [← mem_toSubgroup, ← S.pauliStabilizer_codeSpace]
    intro φ hφ
    rw [map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, hact φ hφ,
      smul_smul, ha, one_smul]
  · intro h
    by_cases hP : P ∈ S.normalizer
    · obtain ⟨a, ha⟩ := toSymp_mem_hat_iff.1 (h hP)
      refine ⟨Complex.I ^ (-a).val, fun ψ _ φ hφ => ?_⟩
      have hPa : P = scalar (-a) * (scalar a * P) := by
        rw [← mul_assoc, ← GenPauli.scalar_add, neg_add_cancel, GenPauli.scalar_zero, one_mul]
      rw [hPa, map_mul, toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
        hφ _ ha, dotProduct_smul, smul_eq_mul]
    · obtain ⟨M, hM⟩ := S.exists_isBasis
      refine ⟨0, fun ψ hψ φ hφ => ?_⟩
      rw [zero_mul]
      refine star_dotProduct_eq_zero_of_mem_syndromeSpace hM.isGeneratedBy.isHermitian
        (Ne.symm (mt hM.isGeneratedBy.syndrome_eq_zero_iff.1 hP))
        (hM.isGeneratedBy.syndromeSpace_zero.symm ▸ hψ) ?_
      rw [hM.isGeneratedBy.syndromeSpace_syndrome, codeSpace_conj]
      exact Submodule.mem_map_of_mem hφ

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
    have hspan : ∀ B ∈ Submodule.span ℂ (toMatrix '' 𝓔),
        ∃ c : Symp ι F2 → ℂ, (∀ v, c v ≠ 0 → ∃ E ∈ 𝓔, E.toSymp = v) ∧
          B = ∑ v : Symp ι F2, c v • toMatrix (ofSymp v : Pauli ι) := by
      intro B hB
      induction hB using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨E, hE, rfl⟩ := h
        refine ⟨Pi.single E.toSymp (phaseChar E.phase), fun v hv => ?_, ?_⟩
        · have hvE : v = E.toSymp := by
            by_contra hne
            exact hv (Pi.single_eq_of_ne hne _)
          exact ⟨E, hE, hvE.symm⟩
        · rw [Finset.sum_eq_single E.toSymp]
          · rw [Pi.single_eq_same]
            conv_lhs => rw [GenPauli.eq_scalar_mul_ofSymp E]
            rw [map_mul, GenPauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]
          · intro v _ hv
            rw [Pi.single_eq_of_ne hv, zero_smul]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
      | zero =>
        exact ⟨0, fun _ hv => absurd rfl hv, by simp⟩
      | add _ _ _ _ ih₁ ih₂ =>
        obtain ⟨c₁, hc₁, rfl⟩ := ih₁
        obtain ⟨c₂, hc₂, rfl⟩ := ih₂
        refine ⟨c₁ + c₂, fun v hv => ?_, ?_⟩
        · by_cases h1 : c₁ v = 0
          · exact hc₂ v fun h2 => hv (by simp [h1, h2])
          · exact hc₁ v h1
        · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      | smul a _ _ ih =>
        obtain ⟨c, hc, rfl⟩ := ih
        refine ⟨a • c, fun v hv => hc v (right_ne_zero_of_mul hv), ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    obtain ⟨c, hc, rfl⟩ := hspan A hA
    have hproj :
        (∑ v : Symp ι F2, c v • toMatrix (ofSymp v : Pauli ι)) * S.projector = 0 := by
      apply Matrix.mulVecLin_injective
      refine LinearMap.ext fun ψ => ?_
      simp only [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec,
        S.projector_eq_projMatrix]
      exact hAQ _ (S.codeSpace.projMatrix_mulVec_mem ψ)
    have hcv : ∃ v, c v ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hA0 (Finset.sum_eq_zero fun v _ => by rw [h0 v, zero_smul])
    obtain ⟨v, hv⟩ := hcv
    obtain ⟨E, hE, hEv⟩ := hc v hv
    have htr0 : ((toMatrix (ofSymp v : Pauli ι))ᴴ *
        ((∑ w : Symp ι F2, c w • toMatrix (ofSymp w : Pauli ι)) * S.projector)).trace = 0 :=
      by rw [hproj, Matrix.mul_zero, Matrix.trace_zero]
    rw [Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum] at htr0
    have htr_eq : ∑ w : Symp ι F2,
        ((toMatrix (ofSymp v : Pauli ι))ᴴ *
          (c w • toMatrix (ofSymp w : Pauli ι) * S.projector)).trace =
        c v * (finrank ℂ S.codeSpace : ℂ) := by
      rw [Finset.sum_eq_single v]
      · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc,
          conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul,
          S.projector_eq_projMatrix, Submodule.trace_projMatrix]
      · intro w _ hwv
        by_cases hcw : c w = 0
        · simp [hcw]
        · obtain ⟨F, hF, hFw⟩ := hc w hcw
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, projector,
            Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum,
            Matrix.mul_sum, Matrix.trace_sum]
          have hsum0 : ∑ P ∈ Finset.univ.filter (· ∈ S),
              ((toMatrix (ofSymp v : Pauli ι))ᴴ *
                (toMatrix (ofSymp w : Pauli ι) * toMatrix P)).trace = 0 := by
            refine Finset.sum_eq_zero fun P hP => ?_
            rw [conjTranspose_toMatrix, ← map_mul, ← map_mul, Pauli.trace_toMatrix,
              ite_eq_right]
            intro h0
            have hhat : (E⁻¹ * F).toSymp ∈ S.hat := by
              have hP' : P ∈ S := (Finset.mem_filter.1 hP).2
              have hsymp : (E⁻¹ * F).toSymp = P⁻¹.toSymp := by
                rw [GenPauli.toSymp_mul, GenPauli.toSymp_mul, GenPauli.toSymp_inv,
                  GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp, ← add_assoc] at h0
                rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, GenPauli.toSymp_inv, hEv, hFw]
                exact eq_neg_of_add_eq_zero_left h0
              rw [hsymp]
              exact toSymp_mem_hat (inv_mem hP')
            exact hcontra E hE F hF (by rw [hEv, hFw]; exact hwv.symm) hhat
          rw [hsum0, mul_zero, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [htr_eq] at htr0
    have hdim : (finrank ℂ S.codeSpace : ℂ) ≠ 0 := by
      rw [S.finrank_codeSpace]
      exact_mod_cast (pow_pos two_pos S.numLogical).ne'
    exact hv ((mul_eq_zero.1 htr0).resolve_right hdim)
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
