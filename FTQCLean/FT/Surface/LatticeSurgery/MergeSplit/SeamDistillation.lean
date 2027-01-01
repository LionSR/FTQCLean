/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.SeamGadget
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.SurgeryDistillation

/-!
# Distillation of injected magic states with a joint measurement in one circuit

* `distilled_injection_seam`: the theorem `distilled_injection_surgery`, where the joint measurement
  is the circuit with separate rounds, merge, and separate rounds (`SeamGadget.lean`).

The hypotheses and the parts that are not proved are those of `SurgeryDistillation.lean`: the other
Clifford operations are blocks in the model `IsNoisyClifford`, and that the protocol has such a
joint measurement is the hypothesis `hprot`.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT IndependentNoise LogicalQubits
  FaultyOperation
open scoped ComplexOrder

namespace FowlerCircuit

theorem seamFail_mem {m T k t₁ t₂ : ℕ} {b : CheckBasis} {p : ℝ}
    {dec : Decoder (windowProblem b.other b m T k t₁ t₂)}
    {dec' : Decoder (seamProblem b m T k t₁ t₂)} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ seamFail p dec dec' ∧ seamFail p dec dec' ≤ 1 := by
  have hw := isLocalStochastic_seamWeight (b := b) (m := m) (T := T) (k := k) (t₁ := t₁)
    (t₂ := t₂) hp0 hp1
  refine ⟨sum_nonneg fun E _ => hw.nonneg E, ?_⟩
  rw [← hw.sum_eq_one]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun E _ _ => hw.nonneg E

/-- **Distillation of injected magic states with a joint measurement in one circuit** (circuit-level
noise of rate `p ≤ 1/62720`). As `distilled_injection`, but one joint measurement `Z₁ Z₂` of two
logical qubits in the protocol is done by the noisy circuit with `T' + 1` rounds on two patches of
distances `k + 1` and `m' - k`, which are merged in the rounds `t₁ ≤ r < t₂`. It adds
`seamBound m' T' k t₁ t₂ p` to the failure probability `M` of the other blocks. -/
theorem distilled_injection_seam {m T n S r : ℕ} {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720)
    (hm : 3 ≤ m) (hr : 3 ≤ r) (hrp : 231 * (r * (r + 1)) * p < 1)
    {decX : Decoder (injProblem .X m T)} (hdecX : IsInjectionDecoder p decX)
    {decZ : Decoder (injProblem .Z m T)} (hdecZ : IsInjectionDecoder p decZ)
    {ψ : (Qubit m T → F2) → ℂ}
    (hψ : ψ = cornerKet m T (Real.cos (Real.pi / 8) : ℝ) (Real.sin (Real.pi / 8) : ℝ))
    {τ : Matrix (Fin 2) (Fin 2) ℂ} (hτ : τ.PosSemidef) (hτ1 : τ.trace = 1)
    (hX : (FinTwo.pauliX * τ).trace.re = postselectedExpectation p r decX (vecMulVec ψ (star ψ)))
    (hZ : (FinTwo.pauliZ * τ).trace.re = postselectedExpectation p r decZ (vecMulVec ψ (star ψ)))
    -- the joint measurement
    {m' T' k t₁ t₂ : ℕ} {b : CheckBasis} (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ m')
    (ht : t₁ < t₂) (ht₂ : t₂ ≤ T' + 1)
    {decS : Decoder (windowProblem b.other b m' T' k t₁ t₂)} (hdecS : IsWindowDecoder p decS)
    {decP : Decoder (seamProblem b m' T' k t₁ t₂)} (hdecP : IsSeamDecoder p decP)
    {V : Matrix (Qubit m' T' → F2) (F2 × F2) ℂ} (hV : IsSeamEncoder b m' T' k V)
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
    (hout : IsNoisyClifford dec (A (blockExt (seamMeasurement p decS decP V) R ρ)) out)
    {δ M : ℝ} (hδ : δ = postselectedError m T p / (1 - 231 * (r * (r + 1)) * p))
    (hM : M = Fintype.card I *
      (5 * (S + 2) * (n + 1) * √(p * 980) ^ (n + 1) / (1 - √(p * 980)))) :
    wrongWeight (noisyOutput p out) ≤ 35 * δ ^ 3 + (M + seamBound m' T' k t₁ t₂ p) ∧
      1 - 15 * δ - (M + seamBound m' T' k t₁ t₂ p) ≤ (noisyOutput p out).trace.re ∧
      (15 * δ + (M + seamBound m' T' k t₁ t₂ p) < 1 →
        wrongWeight (noisyOutput p out) / (noisyOutput p out).trace.re ≤
          (35 * δ ^ 3 + (M + seamBound m' T' k t₁ t₂ p)) /
            (1 - 15 * δ - (M + seamBound m' T' k t₁ t₂ p))) := by
  have hp1 : p ≤ 1 := by linarith
  obtain ⟨hε0, hε1⟩ := seamFail_mem (dec := decS) (dec' := decP) hp.le hp1
  have hε : seamFail p decS decP ≤ seamBound m' T' k t₁ t₂ p :=
    seamFail_le hp (by linarith) hk1 hk2 ht hdecS hdecP
  obtain ⟨h1, h2, -⟩ := distilled_injection_faulty hp hp0 hm hr hrp hdecX hdecZ hψ hτ hτ1 hX hZ
    hε0 hε1 ((isFaulty_seamMeasurement hp.le hp1 (by omega) ht ht₂ hV).blockExtLin R)
    (isCP_measureZZ.blockExtLin R) hA hA1 hρ hρ1 hprot hn hdec hout hδ hM
  have hwrong := h1.trans (add_le_add_right (add_le_add_right hε M) (35 * δ ^ 3))
  have hacc : 1 - 15 * δ - (M + seamBound m' T' k t₁ t₂ p) ≤ (noisyOutput p out).trace.re := by
    linarith
  refine ⟨hwrong, hacc, fun hlt => ?_⟩
  have h0 : 0 ≤ wrongWeight (noisyOutput p out) := by
    refine wrongWeight_nonneg (posSemidef_sum _ fun E _ => (hout.posSemidef E).smul ?_)
    exact_mod_cast blockWeight_nonneg hp.le hp1 E
  exact div_le_div₀ (h0.trans hwrong) hwrong (by linarith) hacc

end FowlerCircuit
