/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Injection.DistilledInjection
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.FaultyChannel

/-!
# Distillation of injected magic states with a joint measurement by merge and split

In `DistilledInjection.lean` the Clifford part of 15-to-1 distillation is a model
(`IsNoisyClifford`): if a block fails, the output is arbitrary. Here **a joint measurement in the
Clifford part is the noisy circuit of merge and split**, and its error is a theorem.

The protocol is written as `A ∘ (M ⊗ id)` on a state `ρ`: `ρ` is the state before the joint
measurement, `M` is the ideal measurement of `Z₁ Z₂` of two of the logical qubits, and `A` is the
rest of the protocol with the postselection. The noisy protocol has the operation
`logicalMeasurement` of merge and split in the place of `M`.

* `faulty_bounds`: a faulty operation in a protocol adds its failure probability to the weight of
  the wrong output, and removes at most this probability from the acceptance.
* `distilled_injection_faulty`: the theorem of `DistilledInjection.lean` with an additional faulty
  operation. By `IsFaulty.comp` this operation may be a composition of several ones.
* `distilled_injection_surgery`: **the case of one joint measurement by merge and split**.

## What is not proved

* All other Clifford operations are still blocks in the model `IsNoisyClifford`.
* That the protocol can be written in this form is a hypothesis (`hprot`); the protocol is not
  compiled to joint measurements here.
* The two logical qubits are encoded without errors before the joint measurement, and decoded after
  it with ideal measurements of the checks (`PostMeasurement.lean`).
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT IndependentNoise LogicalQubits
  FaultyOperation
open scoped ComplexOrder

namespace FowlerCircuit

/-- The weight of the wrong output is additive. -/
theorem wrongWeight_smul_add (c : ℝ) (ω τ : Matrix F2 F2 ℂ) :
    wrongWeight ((c : ℂ) • ω + τ) = c * wrongWeight ω + wrongWeight τ := by
  unfold wrongWeight
  rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re,
    Complex.re_ofReal_mul]

/-- **A faulty operation in a protocol** adds its failure probability `ε` to the weight of the wrong
output, and removes at most `ε` from the acceptance. The rest `A` of the protocol is completely
positive and does not increase the trace. -/
theorem faulty_bounds {k l : Type} [Fintype k] [Fintype l] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {N M : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ} (h : IsFaulty ε N M) (hM : IsCP M)
    {A : Matrix l l ℂ →ₗ[ℂ] Matrix F2 F2 ℂ} (hA : IsCP A)
    (hA1 : ∀ X : Matrix l l ℂ, X.PosSemidef → (A X).trace.re ≤ X.trace.re)
    {ρ : Matrix k k ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hω1 : (A (M ρ)).trace.re ≤ 1) :
    (A (N ρ)).PosSemidef ∧ (A (N ρ)).trace.re ≤ 1 ∧
      wrongWeight (A (N ρ)) ≤ wrongWeight (A (M ρ)) + ε ∧
        (A (M ρ)).trace.re - ε ≤ (A (N ρ)).trace.re := by
  obtain ⟨τ, hτ, hτ1, hN⟩ := h.exists_remainder hρ hρ1
  have hω := hA.posSemidef (hM.posSemidef hρ)
  have hAτ := hA.posSemidef hτ
  have hAτ1 : (A τ).trace.re ≤ ε := (hA1 τ hτ).trans_eq (by rw [hτ1, Complex.ofReal_re])
  have hAτ0 := (Complex.nonneg_iff.1 hAτ.trace_nonneg).1
  have hω0 := (Complex.nonneg_iff.1 hω.trace_nonneg).1
  have h1 : A (N ρ) = ((1 - ε : ℝ) : ℂ) • A (M ρ) + A τ := by rw [hN, map_add, map_smul]
  have htr : (A (N ρ)).trace.re = (1 - ε) * (A (M ρ)).trace.re + (A τ).trace.re := by
    rw [h1, trace_add, trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  have h2 : 0 ≤ 1 - ε := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]
    exact (hω.smul (by exact_mod_cast h2)).add hAτ
  · rw [htr]
    nlinarith
  · rw [h1, wrongWeight_smul_add]
    have h3 := (wrongWeight_le_trace hAτ).trans hAτ1
    have h4 := mul_nonneg hε0 (wrongWeight_nonneg hω)
    linarith
  · rw [htr]
    have h3 := mul_le_mul_of_nonneg_left hω1 hε0
    linarith

/-- **Distillation of injected magic states with a faulty operation** `N` in the protocol. The
statement is that of `distilled_injection` with the additional failure probability `ε` of the
operation `N`. The ideal protocol has the ideal operation `M` in its place (`hprot`). -/
theorem distilled_injection_faulty {m T n S r : ℕ} {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720)
    (hm : 3 ≤ m) (hr : 3 ≤ r) (hrp : 231 * (r * (r + 1)) * p < 1)
    {decX : Decoder (injProblem .X m T)} (hdecX : IsInjectionDecoder p decX)
    {decZ : Decoder (injProblem .Z m T)} (hdecZ : IsInjectionDecoder p decZ)
    {ψ : (Qubit m T → F2) → ℂ}
    (hψ : ψ = cornerKet m T (Real.cos (Real.pi / 8) : ℝ) (Real.sin (Real.pi / 8) : ℝ))
    {τ : Matrix (Fin 2) (Fin 2) ℂ} (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1)
    (hX : (FinTwo.pauliX * τ).trace.re = postselectedExpectation p r decX (vecMulVec ψ (star ψ)))
    (hZ : (FinTwo.pauliZ * τ).trace.re = postselectedExpectation p r decZ (vecMulVec ψ (star ψ)))
    -- the faulty operation in the protocol
    {k l : Type} [Fintype k] [Fintype l] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {N M₀ : Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ} (hN : IsFaulty ε N M₀) (hM₀ : IsCP M₀)
    {A : Matrix l l ℂ →ₗ[ℂ] Matrix F2 F2 ℂ} (hA : IsCP A)
    (hA1 : ∀ X : Matrix l l ℂ, X.PosSemidef → (A X).trace.re ≤ X.trace.re)
    {ρ : Matrix k k ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hprot : A (M₀ ρ) = idealDistillation τ)
    -- the other blocks
    {I : Type} [Fintype I] [DecidableEq I] {β : I → CheckBasis} (hn : 1 ≤ n)
    {dec : ∀ i, Decoder (problem (β i) n S)} (hdec : ∀ i, IsMatchingDecoder p p (dec i))
    {out : BlockFaults β n S → Matrix F2 F2 ℂ} (hout : IsNoisyClifford dec (A (N ρ)) out)
    {δ M : ℝ} (hδ : δ = postselectedError m T p / (1 - 231 * (r * (r + 1)) * p))
    (hM : M = Fintype.card I *
      (5 * (S + 2) * (n + 1) * √(p * 980) ^ (n + 1) / (1 - √(p * 980)))) :
    wrongWeight (noisyOutput p out) ≤ 35 * δ ^ 3 + (M + ε) ∧
      1 - 15 * δ - (M + ε) ≤ (noisyOutput p out).trace.re ∧
      (15 * δ + (M + ε) < 1 → wrongWeight (noisyOutput p out) / (noisyOutput p out).trace.re ≤
        (35 * δ ^ 3 + (M + ε)) / (1 - 15 * δ - (M + ε))) := by
  obtain ⟨hF, -, -, -⟩ :=
    postselected_magic_state hp hp0 hm hr hrp hdecX hdecZ hψ hτ hτ1 hX hZ hδ
  obtain ⟨q, hq⟩ : ∃ q : ℝ, (magicProjector * τ).trace.re = 1 - q := ⟨1 - _, by ring⟩
  have hqδ : q ≤ δ := by linarith
  obtain ⟨hq0, -⟩ := infidelity_mem hτ hτ1 hq
  obtain ⟨h1, h2, h3⟩ := idealDistillation_bounds hτ hτ1 hq
  rw [← hprot] at h1 h2 h3
  obtain ⟨g1, g2, g3, g4⟩ := faulty_bounds hε0 hε1 hN hM₀ hA hA1 hρ hρ1 h3
  have hblocks : ∑ i, logicalFail p p (dec i) ≤ M := by
    rw [hM, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun i _ =>
      eightStep_logicalFail_le hp (by linarith) hn (hdec i)
  obtain ⟨h4, h5⟩ := noisyOutput_bounds hp.le (by linarith) hout g1 g2
  have hcube : q ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ hq0 hqδ 3
  have hwrong : wrongWeight (noisyOutput p out) ≤ 35 * δ ^ 3 + (M + ε) := by linarith
  have hacc : 1 - 15 * δ - (M + ε) ≤ (noisyOutput p out).trace.re := by linarith
  refine ⟨hwrong, hacc, fun hlt => ?_⟩
  have hM0 : 0 ≤ M := (sum_nonneg fun i _ => ?_).trans hblocks
  · have hδ0 : 0 ≤ δ := hq0.trans hqδ
    exact div_le_div₀ (by positivity) hwrong (by linarith) hacc
  · have hw := (circuit (β i) n S).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
      fun k => (strength_self p k).le.trans (by linarith)
    exact sum_nonneg fun Φ _ => hw.nonneg Φ

/-- The bound for the logical failure probability of merge and split (`eventProb_rest_le`). -/
noncomputable def jointBound (m T k : ℕ) (p : ℝ) : ℝ :=
  5 * (T + 2) * (m + 1) * √(p * 980) ^ (k + 1) / (1 - √(p * 980)) +
    5 * (T + 2) * (m + 1) * √(p * 980) ^ (m - k) / (1 - √(p * 980)) +
    (5 * (m + 1) * √(p * 980) ^ (T + 1) / (1 - √(p * 980)) +
      5 * (m + 1) * √(p * 980) ^ min (k + 1) (m - k) / (1 - √(p * 980))) +
    4 * (T + 2) * (m + 1) * √(p * 4900) ^ (m + 1) / (1 - √(p * 4900))

/-- **Distillation of injected magic states with a joint measurement by merge and split**
(circuit-level noise of rate `p ≤ 1/62720`). As `distilled_injection`, but one joint measurement
`Z₁ Z₂` of two logical qubits in the protocol is done by the noisy circuit of merge and split: two
patches of distances `k + 1` and `m' - k` are merged for `T' + 1` rounds. `ρ` is the state before
this measurement, of the two logical qubits and all other systems `R`, and `A` is the rest of the
protocol. The error of the joint measurement is not a model: it adds `jointBound m' T' k p` to the
failure probability `M` of the other blocks. -/
theorem distilled_injection_surgery {m T n S r : ℕ} {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720)
    (hm : 3 ≤ m) (hr : 3 ≤ r) (hrp : 231 * (r * (r + 1)) * p < 1)
    {decX : Decoder (injProblem .X m T)} (hdecX : IsInjectionDecoder p decX)
    {decZ : Decoder (injProblem .Z m T)} (hdecZ : IsInjectionDecoder p decZ)
    {ψ : (Qubit m T → F2) → ℂ}
    (hψ : ψ = cornerKet m T (Real.cos (Real.pi / 8) : ℝ) (Real.sin (Real.pi / 8) : ℝ))
    {τ : Matrix (Fin 2) (Fin 2) ℂ} (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1)
    (hX : (FinTwo.pauliX * τ).trace.re = postselectedExpectation p r decX (vecMulVec ψ (star ψ)))
    (hZ : (FinTwo.pauliZ * τ).trace.re = postselectedExpectation p r decZ (vecMulVec ψ (star ψ)))
    -- the joint measurement
    {m' T' k : ℕ} {b : CheckBasis} (hk : k < m')
    {decS : Decoder (surgeryProblem b.other m' T' k)} (hdecS : IsSurgeryDecoder p decS)
    {decP : Decoder (pairProblem b m' T' hk)} (hdecP : IsPairDecoder p decP)
    {V : Matrix (Qubit m' T' → F2) (F2 × F2) ℂ} (hV : IsEncoder b m' T' k V)
    -- the protocol
    {R : Type} [Fintype R] {A : Matrix ((F2 × F2 × F2) × R) ((F2 × F2 × F2) × R) ℂ →ₗ[ℂ]
      Matrix F2 F2 ℂ} (hA : IsCP A)
    (hA1 : ∀ X : Matrix ((F2 × F2 × F2) × R) ((F2 × F2 × F2) × R) ℂ, X.PosSemidef →
      (A X).trace.re ≤ X.trace.re)
    {ρ : Matrix ((F2 × F2) × R) ((F2 × F2) × R) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1)
    (hprot : A (blockExt measureZZ R ρ) = idealDistillation τ)
    -- the other blocks
    {I : Type} [Fintype I] [DecidableEq I] {β : I → CheckBasis} (hn : 1 ≤ n)
    {dec : ∀ i, Decoder (problem (β i) n S)} (hdec : ∀ i, IsMatchingDecoder p p (dec i))
    {out : BlockFaults β n S → Matrix F2 F2 ℂ}
    (hout : IsNoisyClifford dec (A (blockExt (logicalMeasurement p decS decP V) R ρ)) out)
    {δ M : ℝ} (hδ : δ = postselectedError m T p / (1 - 231 * (r * (r + 1)) * p))
    (hM : M = Fintype.card I *
      (5 * (S + 2) * (n + 1) * √(p * 980) ^ (n + 1) / (1 - √(p * 980)))) :
    wrongWeight (noisyOutput p out) ≤ 35 * δ ^ 3 + (M + jointBound m' T' k p) ∧
      1 - 15 * δ - (M + jointBound m' T' k p) ≤ (noisyOutput p out).trace.re ∧
      (15 * δ + (M + jointBound m' T' k p) < 1 →
        wrongWeight (noisyOutput p out) / (noisyOutput p out).trace.re ≤
          (35 * δ ^ 3 + (M + jointBound m' T' k p)) /
            (1 - 15 * δ - (M + jointBound m' T' k p))) := by
  have hp1 : p ≤ 1 := by linarith
  obtain ⟨hε0, hε1⟩ := jointFail_mem hp.le hp1 decS decP
  have hε : jointFail p decS decP ≤ jointBound m' T' k p :=
    eventProb_rest_le hp (by linarith) hk hdecS hdecP
  obtain ⟨h1, h2, -⟩ := distilled_injection_faulty hp hp0 hm hr hrp hdecX hdecZ hψ hτ hτ1 hX hZ
    hε0 hε1 ((isFaulty_logicalMeasurement hp.le hp1 decS decP hV).blockExtLin R)
    (isCP_measureZZ.blockExtLin R) hA hA1 hρ hρ1 hprot hn hdec hout hδ hM
  have hwrong := h1.trans (add_le_add_right (add_le_add_right hε M) (35 * δ ^ 3))
  have hacc : 1 - 15 * δ - (M + jointBound m' T' k p) ≤ (noisyOutput p out).trace.re := by
    linarith
  refine ⟨hwrong, hacc, fun hlt => ?_⟩
  have h0 : 0 ≤ wrongWeight (noisyOutput p out) := by
    refine wrongWeight_nonneg (posSemidef_sum _ fun E _ => (hout.posSemidef E).smul ?_)
    exact_mod_cast blockWeight_nonneg hp.le hp1 E
  exact div_le_div₀ (h0.trans hwrong) hwrong (by linarith) hacc

end FowlerCircuit
