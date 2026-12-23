/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.DecoderMovement
import FTQCLean.FT.Threshold.LogicalChoiCertificate

/-!
# The coherent Choi test for a native SUM with terminal recoveries

Sampling one constant word of each polynomial-code fibre recovers
its logical coordinate on encoded data. This sampling is a proof
device, not a physical decoder on arbitrary data. The operation under
test is a marked native SUM followed by both actual clean terminal
recoveries. Each tested outcome retains the two workspaces.
-/

open Finset Matrix
open scoped BigOperators Matrix Polynomial

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport JointPhaseExtractionFault
open FTQCLean.LogicalChoiCertificate

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "A" => (ZMod p × ZMod p)
local notation "Env" => OtherPorts I p
local notation "E₄" => ((Env × Env) × (Env × Env))

noncomputable local instance physicalChoiEnv : Fintype Env := inferInstance
noncomputable local instance physicalChoiEnvPair : Fintype (Env × Env) := inferInstance

noncomputable section

/-- The sampling amplitude of a polynomial logical basis ket. -/
def polynomialSampleScale (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ) : ℂ :=
  syndromeAmplitude (zeroLabelCode α hα d).toAddSubgroup

omit [Fintype I] [DecidableEq I] in
theorem polynomialSampleScale_ne_zero [Finite I] (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ) :
    polynomialSampleScale α hα d ≠ 0 := by
  classical
  have hcard : 0 < Nat.card (zeroLabelCode α hα d).toAddSubgroup := Nat.card_pos
  have hs : 0 < Real.sqrt (Nat.card (zeroLabelCode α hα d).toAddSubgroup : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast hcard)
  simp only [polynomialSampleScale, syndromeAmplitude, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
  exact hs.ne'

omit [DecidableEq I] in
/-- Interpolation shows that the constant word at label b is in an
encoded basis fibre precisely when that fibre has label b. -/
theorem polynomialLabelKet_constant (α : U) (hi : Function.Injective α)
    (hα : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I) (a b : ZMod p) :
    polynomialLabelKet α hα d a (fun _ => b) =
      if b = a then polynomialSampleScale α hα d else 0 := by
  classical
  have hm : (fun _ : I => b - a) ∈ zeroLabelCode α hα d ↔ b = a := by
    constructor
    · intro h
      obtain ⟨g, hg, hzero, he⟩ := (mem_zeroLabelCode α hα).mp h
      have hdg := (Polynomial.degree_le_of_natDegree_le hg).trans_lt
        (show (d : WithBot ℕ) < Fintype.card I by exact_mod_cast hd)
      have hdc : (Polynomial.C (b - a)).degree < Fintype.card I :=
        Polynomial.degree_C_le.trans_lt
          (show (0 : WithBot ℕ) < Fintype.card I by exact_mod_cast Nat.zero_lt_of_lt hd)
      have hz := sum_zeroWeight_eval α hi g hdg
      have hc := sum_zeroWeight_eval α hi (Polynomial.C (b - a)) hdc
      rw [hzero] at hz
      have heq : (∑ i, zeroWeight α i * g.eval (α i)) =
          ∑ i, zeroWeight α i * (Polynomial.C (b - a)).eval (α i) :=
        sum_congr rfl fun i _ => by rw [he i, Polynomial.eval_C]
      rw [heq, hc, Polynomial.eval_C] at hz
      exact sub_eq_zero.mp hz
    · intro h
      subst b
      simpa only [sub_self, Pi.zero_def] using (zeroLabelCode α hα d).zero_mem
  simp only [polynomialLabelKet, syndromeTarget, polynomialSampleScale]
  change (if (fun _ : I => b - a) ∈ zeroLabelCode α hα d then _ else _) = _
  rw [propext hm]
  by_cases hb : b = a <;> simp [hb]

omit [DecidableEq I] in
/-- Read logical coordinates on the encoded subspace, including when
the two blocks are entangled with a reference. -/
theorem encodedPair_constant_sample {R : Type} (α : U) (hi : Function.Injective α)
    (hα : ∀ i, α i ≠ 0) {d : ℕ} (hd : d < Fintype.card I)
    (ψ : R × A → ℂ) (r : R) (b : A) :
    encodedPair α hα d ψ (r, wireWords (fun _ => b.1) (fun _ => b.2)) =
      ψ (r, b) * polynomialSampleScale α hα d ^ 2 := by
  classical
  change joinKets (polynomialLabelKet α hα d) (polynomialLabelKet α hα d) ψ
    (r, wireWords (fun _ => b.1) (fun _ => b.2)) = _
  rw [joinKets_apply, sum_eq_single b]
  · simp [polynomialLabelKet_constant α hi hα hd, pow_two]
  · intro c _ hc
    have hn : ¬ (b.1 = c.1 ∧ b.2 = c.2) := fun he => hc (Prod.ext he.1.symm he.2.symm)
    rcases not_and_or.mp hn with h | h <;> simp [polynomialLabelKet_constant α hi hα hd, h]
  · intro h
    exact (h (mem_univ b)).elim

/-- The reference-logical identity ket without its common normalization. -/
def identityProbe (p : ℕ) : ((ZMod p × ZMod p) × (ZMod p × ZMod p)) → ℂ :=
  fun x => if x.1 = x.2 then 1 else 0

/-- Prepare finite coherent Pauli sectors on the physically encoded
logical Choi ket. The coefficients may depend on the input syndrome,
but not on the logical reference label. -/
def pauliSectorProbe {S J : Type} [Fintype J] (α : U) (hα : ∀ i, α i ≠ 0) (degree : ℕ)
    (P : S → J → QuditPauli p (Wire I)) (w : S → J → ℂ) : (A × S) × W → ℂ :=
  fun x => (∑ j : J, w x.1.2 j • onPair (QuditPauli.toMatrix (P x.1.2 j))
    (encodedPair α hα degree (identityProbe p))) (x.1.1, x.2)

theorem pauliSectorProbe_recordedSpan {S J : Type} [Fintype J]
    (α : U) (hα : ∀ i, α i ≠ 0) (degree : ℕ)
    (P : S → J → QuditPauli p (Wire I)) (w : S → J → ℂ) (D : Finset I)
    (hP : ∀ s j, (P s j).support ⊆ region D) :
    RecordedPairSpan D (encodedPair α hα degree (identityProbe p))
      (pauliSectorProbe α hα degree P w) := by
  intro s
  change (∑ j : J, w s j • onPair (QuditPauli.toMatrix (P s j))
    (encodedPair α hα degree (identityProbe p))) ∈ _
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  exact generator_mem _ _ (hP s j)

section Native

variable {S : Type} {order : List I}
  {K : SUMClock I p order → Type} [∀ i, Fintype (K i)]

/-- Sample the physically corrected branch in the intended SUM frame.
The input syndrome labels the test columns; output recovery registers
remain amplitudes inside each original SUM outcome. -/
def nativePhysicalChoi (α : U) (hα : ∀ i, α i ≠ 0) (degree : ℕ)
    (c d : TerminalBlock I p) (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (v : (A × S) × W → ℂ) : Coeff A S E₄ P.Outcome :=
  fun k (b, report) (a, s) =>
    applyLocalPair c.matrix d.matrix (onPair (P.operator k) v)
      (((a, s), report), wireWords (fun _ => b.1) (fun _ => b.2 + b.1)) /
          polynomialSampleScale α hα degree ^ 2

/-- The physical instrument factors on the certified correctable
span. The same syndrome amplitude works for all logical columns and
includes coherent sums of errors within each outcome. -/
theorem nativePhysicalChoi_factor (α : U) (hi : Function.Injective α)
    (hα : ∀ i, α i ≠ 0) {degree : ℕ} (hdeg : degree < Fintype.card I)
    (c d : TerminalBlock I p) (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (hn : order.Nodup) (ha : ∀ i, i ∈ order) (D : Finset I)
    (hc : c.Fits (D ∪ nativeSUMColumns P) (polynomialLabelKet α hα degree))
    (hd : d.Fits (D ∪ nativeSUMColumns P) (polynomialLabelKet α hα degree))
    {v : (A × S) × W → ℂ}
    (hv : RecordedPairSpan D (encodedPair α hα degree (identityProbe p)) v) :
    ∃ B : P.Outcome → E₄ → S → ℂ,
      nativePhysicalChoi α hα degree c d P v = productCoeff B := by
  classical
  let ψ : A × A → ℂ := fun x => identityProbe p (x.1, (x.2.1, x.2.2 - x.2.1))
  have h (k : P.Outcome) :
      ∃ η : S → E₄ → ℂ, ∀ r s t u w,
        applyLocalPair c.matrix d.matrix (onPair (P.operator k) v) (((r, s), (t, u)), w) =
          encodedPair α hα degree ψ (r, w) * η s (t, u) := by
    have hs := nativeSUM_recordedSpan P D _ hv k
    rw [sum_encodedPair order hn ha α hα degree (identityProbe p)] at hs
    exact localTerminals_correctRecordedSpan
      (c.certificate hc) (d.certificate hd) Subset.rfl Subset.rfl ψ hs
  choose η hη using h
  refine ⟨fun k e s => η k s e, ?_⟩
  funext k y x
  rcases y with ⟨b, t, u⟩
  rcases x with ⟨a, s⟩
  change applyLocalPair c.matrix d.matrix (onPair (P.operator k) v)
      (((a, s), (t, u)), wireWords (fun _ => b.1) (fun _ => b.2 + b.1)) /
          polynomialSampleScale α hα degree ^ 2 = if b = a then η k s (t, u) else 0
  rw [hη, encodedPair_constant_sample α hi hα hdeg ψ a (b.1, b.2 + b.1)]
  have hs := pow_ne_zero 2 (polynomialSampleScale_ne_zero α hα degree)
  have hp : ψ (a, (b.1, b.2 + b.1)) = if b = a then 1 else 0 := by
    simp [ψ, identityProbe, eq_comm]
  rw [hp, mul_right_comm, mul_div_cancel_right₀ _ hs]
  split <;> simp_all

/-- One mixed syndrome probe has zero logical leakage for this native
gate-plus-recovery instrument. The admitted span and the actual
terminal correction budgets are checked as separate premises. -/
theorem nativePhysicalChoi_zero [Fintype S] (τ : S → ℝ)
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {degree : ℕ} (hdeg : degree < Fintype.card I)
    (c d : TerminalBlock I p) (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (hn : order.Nodup) (ha : ∀ i, i ∈ order) (D : Finset I)
    (hc : c.Fits (D ∪ nativeSUMColumns P) (polynomialLabelKet α hα degree))
    (hd : d.Fits (D ∪ nativeSUMColumns P) (polynomialLabelKet α hα degree))
    {v : (A × S) × W → ℂ}
    (hv : RecordedPairSpan D (encodedPair α hα degree (identityProbe p)) v) :
    probeLeak τ (nativePhysicalChoi α hα degree c d P v) = 0 := by
  obtain ⟨B, hB⟩ := nativePhysicalChoi_factor α hi hα hdeg c d P hn ha D hc hd hv
  rw [hB, probeLeak_product]

/-- Physically encoded coherent finite Pauli sectors furnish a
concrete admitted space for the zero-leakage theorem. The following
gate's marked columns are still included in both decoder budgets. -/
theorem nativePhysicalChoi_zero_pauliSectors [Fintype S] {J : Type} [Fintype J]
    (τ : S → ℝ)
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {degree : ℕ} (hdeg : degree < Fintype.card I)
    (c d : TerminalBlock I p) (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (hn : order.Nodup) (ha : ∀ i, i ∈ order) (D : Finset I)
    (hc : c.Fits (D ∪ nativeSUMColumns P) (polynomialLabelKet α hα degree))
    (hd : d.Fits (D ∪ nativeSUMColumns P) (polynomialLabelKet α hα degree))
    (E : S → J → QuditPauli p (Wire I)) (w : S → J → ℂ)
    (hE : ∀ s j, (E s j).support ⊆ region D) :
    probeLeak τ (nativePhysicalChoi α hα degree c d P (pauliSectorProbe α hα degree E w)) = 0 :=
  nativePhysicalChoi_zero τ α hi hα hdeg c d P hn ha D hc hd
    (pauliSectorProbe_recordedSpan α hα degree E w D hE)

end Native

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
