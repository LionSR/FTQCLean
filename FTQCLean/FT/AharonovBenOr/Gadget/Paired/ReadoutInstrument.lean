/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.FaultyReadout

/-!
# Exact logical instrument for destructive paired readout
-/

open Matrix Finset
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

noncomputable section

/-- A common physical response, evaluated on every logical basis ket.
Its record includes all retained recovery outcomes. The reference
index is not a control for the physical circuit. -/
def applyReadoutResponse {R S : Type}
    (a : S → W → Q → ℂ) (ψ : R × Q → ℂ) (y : (R × S) × W) : ℂ :=
  ∑ q, ψ (y.1.1, q) * a y.1.2 y.2 q

omit [Fintype I] [DecidableEq I] in
@[simp] theorem applyReadoutResponse_probe {S : Type} (a : S → W → Q → ℂ)
    (q : Q) (s : S) (raw : W) :
    applyReadoutResponse a (identityProbe p) ((q, s), raw) = a s raw q := by
  simp [applyReadoutResponse, identityProbe]

/-- Every nonzero report path selects one column of the *same*
physical response. Probing all columns at once avoids a different
choice of branch scalar for every logical input. -/
theorem readoutResponse_support {S : Type}
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) {D E : Finset I}
    (hcard : 2 * (D ∪ E).card ≤ Fintype.card I - (d + 1))
    (k : PairReportKernel (p := p) E) (a : S → W → Q → ℂ)
    (ha : RecordedPairSpan D (encodedPair α hα d (identityProbe p))
      (applyReadoutResponse a (identityProbe p)))
    (s : S) {raw report : W} (hk : k.weight raw report ≠ 0)
    (q : Q) (hq : q ≠ reportedPairLabel α d report) :
    a s raw q = 0 := by
  obtain ⟨c, hc⟩ := reported_readout_reference α hi hα hd (identityProbe p) hcard k ha s hk
  simpa [identityProbe, hq] using hc q

omit [Fintype I] [DecidableEq I] in
/-- A supported report evaluates the linear response by a single
logical coefficient, preserving the reference and the complex phase. -/
theorem applyReadoutResponse_of_support {R S : Type}
    (a : S → W → Q → ℂ) (ψ : R × Q → ℂ) (r : R) (s : S)
    (raw : W) (q : Q) (h : ∀ v, v ≠ q → a s raw v = 0) :
    applyReadoutResponse a ψ ((r, s), raw) = ψ (r, q) * a s raw q := by
  rw [applyReadoutResponse, sum_eq_single q]
  · intro v _ hv
    simp [h v hv]
  · simp

/-- Each basis input has total mass one before reporting. This is the
diagonal consequence of completeness of the physical response and
does not impose a probability law on superpositions. -/
def ReadoutBasisComplete {S : Type} [Fintype S] (a : S → W → Q → ℂ) : Prop :=
  ∀ q, (∑ raw, ∑ s, a s raw q * star (a s raw q)) = 1

/-- Physical Kraus completeness on the encoded inputs supplies the
basis masses of the response, even if the record alphabet is a
dependent sum of the native circuit outcomes. -/
theorem readoutBasisComplete_of_kraus {S : Type} [Fintype S]
    (M : S → Matrix W Q ℂ) (hM : ∑ s, (M s)ᴴ * M s = 1) :
    ReadoutBasisComplete (fun s raw q => M s raw q) := by
  intro q
  have h := congrArg (fun m : Matrix Q Q ℂ => m q q) hM
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq] at h
  rw [sum_comm]
  simpa only [mul_comm] using h

/-- Restrict a complete physical instrument along an isometric code
embedding. All physical outcomes are retained, so no additional
normalization is needed after restriction. -/
theorem readoutBasisComplete_of_encoded_kraus {A S : Type} [Fintype A]
    [DecidableEq A] [Fintype S] (C : Matrix A Q ℂ) (hC : Cᴴ * C = 1)
    (M : S → Matrix W A ℂ) (hM : ∑ s, (M s)ᴴ * M s = 1) :
    ReadoutBasisComplete (fun s raw q => (M s * C) raw q) := by
  apply readoutBasisComplete_of_kraus (fun s => M s * C)
  calc
    _ = ∑ s, (Cᴴ * ((M s)ᴴ * M s)) * C := by
      apply sum_congr rfl
      intro s _
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [← Matrix.sum_mul, ← Matrix.mul_sum, hM, Matrix.mul_one, hC]

omit [Fintype I] [DecidableEq I] in
/-- A physical Kraus operator restricted to encoded inputs commutes
with adjoining an arbitrary, potentially entangled reference. -/
theorem applyReadoutResponse_eq_mulVec {R S : Type}
    (M : S → Matrix W Q ℂ) (ψ : R × Q → ℂ) (r : R) (s : S) (raw : W) :
    applyReadoutResponse (fun j => M j) ψ ((r, s), raw) =
      (M s *ᵥ fun q => ψ (r, q)) raw := by
  simp only [applyReadoutResponse, Matrix.mulVec, dotProduct, mul_comm]

/-- Exact decoded classical/quantum instrument. Individual raw
reports and recovery histories are not declared independent. The
absolute coefficients follow from completeness, not postselection. -/
theorem decodedReferenceBlock_eq_ideal_of_support {R S : Type} [Fintype S]
    (α : U) (d : ℕ) {E : Finset I}
    (k : PairReportKernel (p := p) E) (a : S → W → Q → ℂ)
    (ha : ∀ s raw report, k.weight raw report ≠ 0 →
      ∀ v, v ≠ reportedPairLabel α d report → a s raw v = 0)
    (hn : ReadoutBasisComplete a) (ψ : R × Q → ℂ) (q : Q) :
    decodedReferenceBlock α d k (applyReadoutResponse a ψ) q =
      idealOutput (fun r => ψ (r, q)) := by
  classical
  have hm : decodedReferenceBlock α d k (applyReadoutResponse a (identityProbe p)) q q q = 1 := by
    have hj (v : Q) (hv : v ≠ q) :
        decodedReferenceBlock α d k (applyReadoutResponse a (identityProbe p)) v q q = 0 := by
      unfold decodedReferenceBlock
      apply sum_eq_zero
      intro raw _
      apply sum_eq_zero
      intro report hr
      by_cases hk : k.weight raw report = 0
      · simp [hk]
      have hv' : q ≠ reportedPairLabel α d report := by
        rwa [(mem_filter.mp hr).2, ne_comm]
      simp only [applyReadoutResponse_probe, ha _ _ _ hk _ hv', zero_mul, sum_const_zero,
        mul_zero]
    have hs := sum_decodedReferenceBlock α d k (applyReadoutResponse a (identityProbe p)) q q
    rw [sum_eq_single q] at hs
    · simpa only [applyReadoutResponse_probe, hn q] using hs
    · exact fun v _ hv => hj v hv
    · simp
  ext r r'
  change _ = ψ (r, q) * star (ψ (r', q))
  rw [← one_mul (ψ (r, q) * star (ψ (r', q))), ← hm]
  simp only [decodedReferenceBlock, sum_mul]
  apply sum_congr rfl
  intro raw _
  apply sum_congr rfl
  intro report hr
  by_cases hk : k.weight raw report = 0
  · simp [hk]
  have hq := (mem_filter.mp hr).2
  have hc (s : S) (v : Q) (hv : v ≠ q) : a s raw v = 0 :=
    ha s raw report hk v (by rwa [hq])
  rw [mul_assoc, sum_mul]
  congr 1
  apply sum_congr rfl
  intro s _
  rw [applyReadoutResponse_of_support a ψ r s raw q (hc s),
    applyReadoutResponse_of_support a ψ r' s raw q (hc s), applyReadoutResponse_probe,
    star_mul]
  ring

/-- Exact decoded classical/quantum instrument. Individual raw
reports and recovery histories are not declared independent. The
absolute coefficients follow from completeness, not postselection. -/
theorem decodedReferenceBlock_eq_ideal {R S : Type} [Fintype S]
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) {D E : Finset I}
    (hcard : 2 * (D ∪ E).card ≤ Fintype.card I - (d + 1))
    (k : PairReportKernel (p := p) E) (a : S → W → Q → ℂ)
    (ha : RecordedPairSpan D (encodedPair α hα d (identityProbe p))
      (applyReadoutResponse a (identityProbe p)))
    (hn : ReadoutBasisComplete a) (ψ : R × Q → ℂ) (q : Q) :
    decodedReferenceBlock α d k (applyReadoutResponse a ψ) q =
      idealOutput (fun r => ψ (r, q)) :=
  decodedReferenceBlock_eq_ideal_of_support α d k a
    (fun s _ _ hk v hv => readoutResponse_support α hi hα hd hcard k a ha s hk v hv)
    hn ψ q

/-- The probability of a reported logical label is the ordinary
Born probability on the input logical/reference ket. -/
theorem decodedReferenceBlock_trace {R S : Type} [Fintype R] [Fintype S]
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) {D E : Finset I}
    (hcard : 2 * (D ∪ E).card ≤ Fintype.card I - (d + 1))
    (k : PairReportKernel (p := p) E) (M : S → Matrix W Q ℂ)
    (ha : RecordedPairSpan D (encodedPair α hα d (identityProbe p))
      (applyReadoutResponse (fun s => M s) (identityProbe p)))
    (hn : ∑ s, (M s)ᴴ * M s = 1) (ψ : R × Q → ℂ) (q : Q) :
    (decodedReferenceBlock α d k (applyReadoutResponse (fun s => M s) ψ) q).trace =
      ∑ r, ψ (r, q) * star (ψ (r, q)) := by
  rw [decodedReferenceBlock_eq_ideal α hi hα hd hcard k _ ha
    (readoutBasisComplete_of_kraus M hn)]
  rfl

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
