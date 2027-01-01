/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.DecoderProfile
import FTQCLean.Stabilizer.Hilbert.PauliBridge
import FTQCLean.Quantum.Code.Locality.LogicalRegions
import FTQCLean.Stabilizer.TopologicalCodes.BPT.Cleaning

/-!
# Logical splits and the number of rival actions

Two sets of sites can support competing errors exactly when their
union supports a logical operator. Within one syndrome at most
the square of the logical dimension many actions can compete.
-/

open Finset Matrix Pauli QCode

namespace StabCode

variable {ι B I : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]
    {S : StabCode ι}
    {U : I → Pauli ι} {T : Finset I}

theorem avoiding_iff_no_logical (S : StabCode ι) (R : Finset ι) :
    S.codeSpace.logicalRegions.Avoiding R ↔
      ∀ v ∈ Symp.dual S.hat, Symp.support v ⊆ R → v ∈ S.hat := by
  rw [← detects_iff_avoiding]
  change (Subalgebra.toSubmodule (supportedOperators (fun _ : ι => F2) R).toSubalgebra ≤
    S.codeSpace.detectable) ↔ _
  rw [← GenPauli.span_toMatrix_support_subset phaseChar isPrimitive_phaseChar_toPhase,
    Submodule.span_le]
  constructor
  · intro h v hv hs
    have ha : toMatrix (herm v) ∈ S.codeSpace.detectable :=
      h ⟨herm v, by simpa [GenPauli.support_def] using hs, rfl⟩
    rw [toMatrix_mem_detectable_iff, mem_normalizer_iff_toSymp, toSymp_herm] at ha
    exact ha hv
  · rintro h _ ⟨P, hp, rfl⟩
    exact toMatrix_mem_detectable_iff.mpr fun hn => h _ (mem_normalizer_iff_toSymp.mp hn) hp

theorem rivals_iff_union (S : StabCode ι) (X Y : Finset ι) :
    ¬ S.codeSpace.logicalRegions.Avoiding (X ∪ Y) ↔
      ∃ P Q : Pauli ι, P.support ⊆ X ∧ Q.support ⊆ Y ∧
        P⁻¹ * Q ∈ S.normalizer ∧ (P⁻¹ * Q).toSymp ∉ S.hat := by
  rw [avoiding_iff_no_logical]
  constructor
  · intro h
    push Not at h
    obtain ⟨v, hv, hxy, hn⟩ := h
    let u := Symp.restrict (X : Set ι) v
    have hu : Symp.support u ⊆ X := coe_subset.mp
      (Symp.mem_supported_iff.mp (Symp.restrict_mem_supported _ _))
    have hm : v ∈ Symp.supported ((X : Set ι) ∪ Y) := by
      rw [Symp.mem_supported_iff, ← coe_union, coe_subset]
      exact hxy
    have hw : Symp.support (v - u) ⊆ Y := coe_subset.mp
      (Symp.mem_supported_iff.mp (Symp.sub_restrict_mem_supported hm))
    refine ⟨herm (-u), herm (v - u), ?_, ?_, ?_⟩
    · simpa [GenPauli.support_def] using hu
    · simpa [GenPauli.support_def] using hw
    · rw [mem_normalizer_iff_toSymp, GenPauli.toSymp_mul, GenPauli.toSymp_inv,
        toSymp_herm, toSymp_herm, neg_neg, add_sub_cancel]
      exact ⟨hv, hn⟩
  · rintro ⟨P, Q, hp, hq, hn, h⟩ he
    refine h (he _ (mem_normalizer_iff_toSymp.mp hn) ?_)
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv]
    apply (Symp.support_add_subset ..).trans
    rw [Symp.support_neg]
    exact union_subset_union hp hq

/-- The competing encodings compress to a Hilbert–Schmidt orthogonal
family of logical operators. -/
theorem Rivals.card_le [Nonempty B] (h : S.Rivals U T) (V : Encoder S.codeSpace B) :
    T.card ≤ Fintype.card B ^ 2 := by
  classical
  rcases T.eq_empty_or_nonempty with ht | ⟨a, ha⟩
  · simp [ht]
  let W (i) := toMatrix (U i) * V.toMatrix
  let R (i : T) := (W a)ᴴ * W i.val
  have he (i j : T) : (R i)ᴴ * R j = (W i.val)ᴴ * W j.val := by
    unfold R
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (W a), show W a * (W a)ᴴ * W j.val = W j.val from
        same_sector V (h.sector a ha _ j.property)]
  have hl : LinearIndependent ℂ R := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
    have h₀ : ((R i)ᴴ * ∑ j, g j • R j).trace = 0 := by rw [hg, Matrix.mul_zero, trace_zero]
    rw [Matrix.mul_sum, trace_sum, sum_eq_single i] at h₀
    · rw [Matrix.mul_smul, he, show (W i.val)ᴴ * W i.val = 1 from error_isometry V _,
        trace_smul, trace_one, smul_eq_mul] at h₀
      exact (mul_eq_zero.mp h₀).resolve_right (by positivity)
    · intro j _ hj
      have ho : ((W i.val)ᴴ * W j.val).trace = 0 :=
        distinct_actions V (h.distinct i.property j.property (mt Subtype.ext hj.symm))
      rw [Matrix.mul_smul, he, trace_smul, ho, smul_zero]
    · simp
  simpa [Module.finrank_matrix, sq] using hl.fintype_card_le_finrank

end StabCode
