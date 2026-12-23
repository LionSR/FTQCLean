/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.FaultyReadout
import FTQCLean.FT.Location.TerminalReportNorm
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.RecoveryOutputError

/-!
# Signed trace-norm error of the native classical reader

This compares two readers on the same true word and reference input.
Changing the quantum state *before* destructive measurement is a separate
physical deviation. The ideal reader decodes the observed true word with no
classical corruption, even when that word is outside the correction radius.
-/

open Matrix Finset
open scoped BigOperators ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open TerminalReportNorm

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

noncomputable section

/-- The measured-word reference block before any classical corruptions,
including the trace over the retained recovery register. -/
def rawWordReference {R S D : Type} [Fintype S] (w : (R × S) × D → ℂ) (raw : D) :
    Matrix R R ℂ :=
  recoveryReduced (fun i s => w ((i, s), raw))

/-- The noiseless classical report kernel at the same native reader. -/
def cleanPairReport : PairReportKernel (p := p) (∅ : Finset I) where
  weight raw report := if raw = report then 1 else 0
  nonneg raw report := by split <;> norm_num
  complete raw := by
    classical
    rw [sum_eq_single raw]
    · simp
    · intro report _ h
      simp [Ne.symm h]
    · simp
  support raw report h j := by
    classical
    have he : raw = report := by
      by_contra hn
      simp [hn] at h
    subst report
    intro i hi
    simp [RecoveryFaultSets.wordSupport] at hi

/-- Rewrite the physical reader in terms of actual decoded bucket
probabilities and reference blocks, preserving absolute weights. -/
theorem decodedReferenceBlock_eq_bucket {R S : Type} [Fintype S]
    (α : U) (d : ℕ) {E : Finset I} (k : PairReportKernel (p := p) E)
    (w : (R × S) × W → ℂ) (q : Q) :
    decodedReferenceBlock α d k w q =
      ∑ raw, (bucket (reportedPairLabel α d) k.weight raw q : ℂ) • rawWordReference w raw := by
  classical
  ext i j
  simp only [decodedReferenceBlock, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    rawWordReference, recoveryReduced_apply, bucket, Complex.ofReal_sum, sum_mul, sum_filter]
  apply sum_congr rfl
  intro raw _
  apply sum_congr rfl
  intro report _
  split <;> simp_all

private theorem bucket_clean (label : W → Q) (w : W) (q : Q) :
    bucket label (cleanPairReport (I := I) (p := p)).weight w q =
      if label w = q then 1 else 0 := by
  classical
  unfold bucket
  rw [sum_eq_single w]
  · simp [cleanPairReport]
  · intro r _ h
    simp [cleanPairReport, Ne.symm h]
  · simp

private theorem word_delta_traceNorm {n : ℕ} (a : Matrix (Fin n) (Fin n) ℂ)
    (α : U) (d : ℕ) {E : Finset I} (k : PairReportKernel (p := p) E) (raw : W) :
    ∑ q, traceNorm
      (((bucket (reportedPairLabel α d) k.weight raw q -
        bucket (reportedPairLabel α d) (cleanPairReport (I := I) (p := p)).weight raw q : ℝ) : ℂ) •
        a) =
      (2 * wrongMass (reportedPairLabel α d) (reportedPairLabel α d) k.weight raw) *
        traceNorm a := by
  simp_rw [bucket_clean, traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
  rw [← sum_mul, sum_abs_signed _ _ k.nonneg k.complete]

/-- End-to-end variation in the *actual* native reader from changing
only its classical report kernel. The coefficient is charged to
the unnormalized reference mass for that same true word. -/
theorem decodedReferenceBlock_reader_traceNorm {n : ℕ} {S : Type} [Fintype S]
    (α : U) (d : ℕ) {E : Finset I} (k : PairReportKernel (p := p) E)
    (w : (Fin n × S) × W → ℂ) :
    ∑ q, traceNorm (decodedReferenceBlock α d k w q -
        decodedReferenceBlock α d (cleanPairReport (I := I) (p := p)) w q) ≤
      ∑ raw, (2 * wrongMass (reportedPairLabel α d) (reportedPairLabel α d) k.weight raw) *
        traceNorm (rawWordReference w raw) := by
  classical
  simp_rw [decodedReferenceBlock_eq_bucket, ← sum_sub_distrib, ← sub_smul, ← Complex.ofReal_sub]
  exact (sum_le_sum fun _ _ => traceNorm_sum_le _).trans_eq
    (sum_comm.trans (sum_congr rfl fun raw _ => word_delta_traceNorm _ α d k raw))

theorem rawWordReference_posSemidef {n : ℕ} {S D : Type} [Fintype S]
    (w : (Fin n × S) × D → ℂ) (raw : D) : (rawWordReference w raw).PosSemidef :=
  recoveryReduced_posSemidef _

/-- The trace-norm mass of every true word is its positive Born mass.
The reference block is not renormalized after measurement. -/
theorem rawWordReference_traceNorm {n : ℕ} {S D : Type} [Fintype S]
    (w : (Fin n × S) × D → ℂ) (raw : D) :
    traceNorm (rawWordReference w raw) =
      (∑ i, ∑ s, w ((i, s), raw) * star (w ((i, s), raw))).re := by
  rw [recoveryTraceNorm_of_posSemidef _ (rawWordReference_posSemidef w raw)]
  simp only [rawWordReference, recoveryReduced_trace, mul_comm]

/-- Uniform probability cap for a classical terminal slot. In particular,
on a unit-mass native input the unhalved bound is twice the cap. -/
theorem decodedReferenceBlock_reader_traceNorm_le {n : ℕ} {S : Type} [Fintype S]
    (α : U) (d : ℕ) {E : Finset I} (k : PairReportKernel (p := p) E)
    (w : (Fin n × S) × W → ℂ) {ε : ℝ}
    (hε : ∀ raw, wrongMass (reportedPairLabel α d) (reportedPairLabel α d) k.weight raw ≤ ε)
    (hw : (∑ raw, (∑ i, ∑ s, w ((i, s), raw) * star (w ((i, s), raw))).re) = 1) :
    ∑ q, traceNorm (decodedReferenceBlock α d k w q -
        decodedReferenceBlock α d (cleanPairReport (I := I) (p := p)) w q) ≤ 2 * ε := by
  refine (decodedReferenceBlock_reader_traceNorm α d k w).trans ?_
  calc
    _ ≤ ∑ raw, (2 * ε) * traceNorm (rawWordReference w raw) :=
      sum_le_sum fun raw _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hε raw) (by norm_num)) (traceNorm_nonneg _)
    _ = _ := by
      rw [← mul_sum]
      simp_rw [rawWordReference_traceNorm]
      rw [hw, mul_one]

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
