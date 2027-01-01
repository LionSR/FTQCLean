/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.Encoder

/-!
# Merge and split as a noisy logical channel

Two logical qubits are encoded in two patches, the patches are merged and split by the noisy
circuit, and the logical qubits are decoded (`PostMeasurement.lean`). This is a linear map from the
states of two qubits to the states of a classical register and two qubits.

* `gadgetMap`: the noisy circuit with the faults `E` and the decoding, on the physical qubits.
* `gadgetMap_comp_encoder`: **for all faults, with the encoder this is the ideal measurement of
  `Z₁ Z₂` followed by logical flips**. The flips depend only on the faults, not on the state.
* `logicalMeasurement_eq`: averaged over the faults, merge and split is the ideal measurement
  followed by a random logical Pauli operator and a random flip of the outcome.
* `diamondNorm_logicalMeasurement_sub_le`: **the distance to the ideal measurement in the diamond
  norm** is at most twice the failure probability.

The diamond norm bounds the error also if the two qubits are entangled with other systems, and it
adds up in a composition of operations (`IndependentNoise.diamondNorm_comp_le`).

## What is not proved

The encoder is ideal, and so are the measurements of the checks after the split (see
`PostMeasurement.lean`). In a composition the qubits are decoded and encoded again between two
operations.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT IndependentNoise LogicalQubits
open scoped ComplexOrder

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis} {k : ℕ}

/-- **An encoder of two qubits in the two patches**: the logical operators of the basis `b.other`
act as `Z₁` and `Z₂`, the preserved operator acts as `X₁ X₂`, and all encoded states are inputs of
the joint measurement. -/
structure IsEncoder (b : CheckBasis) (m T k : ℕ) (V : Matrix (Qubit m T → F2) (F2 × F2) ℂ) :
    Prop where
  /-- The logical operators. -/
  logical : IsLogicalBasis (Pauli.toMatrix (startOp b.other obsParity))
    (Pauli.toMatrix (startOp b.other farParity)) (Pauli.toMatrix (startOp b obsParity)) V
  /-- The checks of the preserved basis fix the encoded states. -/
  preserved : ∀ φ : F2 × F2 → ℂ, star φ ⬝ᵥ φ = 1 → IsPreservedInput b m T k (V *ᵥ φ)
  /-- The checks of the measured basis fix the encoded states. -/
  measured : ∀ φ : F2 × F2 → ℂ, star φ ⬝ᵥ φ = 1 → IsSurgeryInput b.other m T k (V *ᵥ φ)

/-- **The noisy circuit with the faults `E` and the decoding**, as a linear map on the physical
qubits: the sum over the branches `p` and the results `t` of the final checks. The decoders compute
flips from the syndrome. -/
noncomputable def gadgetMap {hk : k < m} (dec : Decoder (surgeryProblem b.other m T k))
    (dec' : Decoder (pairProblem b m T hk)) (E : Finset (openCircuit m T).Mech) :
    Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ →ₗ[ℂ] Matrix (F2 × F2 × F2) (F2 × F2 × F2) ℂ :=
  ∑ p, ∑ t, let s := fun d => finalParity b hk d ⬝ᵥ (openCircuit m T).outcomes E p + t d
    let c := surgeryCorr dec fun d => s (.inl d)
    let K := measureAll (fun d => Pauli.toMatrix (finalCheck b hk d)) t *
      (openCircuit m T).noisyKraus E p
    flipMap (c 0) (c 1) (pairCorr dec' fun d => s (.inr d)) (c 2) ∘ₗ
      placeMap (endParity b.other m T (vertexFun (seamStart k)) ⬝ᵥ
        (openCircuit m T).outcomes E p) ∘ₗ
        logicalMap (patchOp b.other m T k 0) (patchOp b.other m T k 1) (jointOp b m T) ∘ₗ
          sandwich K K

variable {E : Finset (openCircuit m T).Mech}

theorem gadgetMap_pure {hk : k < m} (dec : Decoder (surgeryProblem b.other m T k))
    (dec' : Decoder (pairProblem b m T hk)) (ψ : (Qubit m T → F2) → ℂ) :
    gadgetMap dec dec' E (vecMulVec ψ (star ψ)) = decodedState dec dec' ψ E := by
  unfold gadgetMap decodedState
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  refine sum_congr rfl fun p _ => sum_congr rfl fun t _ => ?_
  rw [sandwich_apply, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, logicalMap_pure,
    ← mulVec_mulVec]
  rw [placeMap_eq, flipMap_registerState, shiftState]
  refine congrArg registerState (funext fun o => ?_)
  have hc : ∀ y o c : F2, (y = o + c) = (y + c = o) := by decide
  unfold branchState
  by_cases h : endParity b.other m T (vertexFun (seamStart k)) ⬝ᵥ (openCircuit m T).outcomes E p =
      o + surgeryCorr dec (fun d => finalParity b hk (.inl d) ⬝ᵥ (openCircuit m T).outcomes E p +
        t (.inl d)) 2
  · rw [ite_eq_left h, ite_eq_left ((hc _ _ _).mp h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((hc _ _ _).mpr h')]
    exact flipState_zero_matrix _ _ _

theorem sum_smul_comp {κ k l n : Type} [Fintype κ] (c : κ → ℂ)
    (Φ : κ → Matrix k k ℂ →ₗ[ℂ] Matrix l l ℂ) (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix k k ℂ) :
    (∑ E, c E • Φ E) ∘ₗ Ψ = ∑ E, c E • (Φ E ∘ₗ Ψ) := by
  refine LinearMap.ext fun X => ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]

/-- **Merge and split with the faults `E` is the ideal measurement of `Z₁ Z₂` followed by logical
flips.** -/
theorem gadgetMap_comp_encoder {hk : k < m} (dec : Decoder (surgeryProblem b.other m T k))
    (dec' : Decoder (pairProblem b m T hk)) {V : Matrix (Qubit m T → F2) (F2 × F2) ℂ}
    (hV : IsEncoder b m T k V) (hE : ∀ μ ∈ E, μ.2.1 ∈ (openCircuit m T).ops μ.1) :
    gadgetMap dec dec' E ∘ₗ sandwich V V = flipMap (surgeryRest dec E 0) (surgeryRest dec E 1)
      (pairRest dec' E) (surgeryRest dec E 2) ∘ₗ measureZZ := by
  refine eq_of_pure fun φ hφ => ?_
  have hS : ∀ φ : F2 × F2 → ℂ,
      Pauli.toMatrix (startOp b.other (obsParity + farParity)) *ᵥ (V *ᵥ φ) =
        V *ᵥ fun x => F2.sign ℂ (x.1 + x.2) * φ x := by
    intro φ
    rw [startOp_add, map_mul, ← mulVec_mulVec, hV.logical.z₂, hV.logical.z₁]
    refine congrArg (V *ᵥ ·) (funext fun x => ?_)
    rw [F2.sign_add, mul_assoc]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, sandwich_apply, mul_vecMulVec, vecMulVec_mul,
    ← star_mulVec, gadgetMap_pure, decodedState_eq dec dec' (hV.preserved φ hφ)
      (hV.measured φ hφ) hE, ← flipMap_registerState]
  exact congrArg _ (registerState_idealState_encoded hV.logical hS φ)

/-- **The logical operation of merge and split**: encoding, the noisy circuit and the decoding,
averaged over the faults. -/
noncomputable def logicalMeasurement (p : ℝ) {hk : k < m}
    (dec : Decoder (surgeryProblem b.other m T k)) (dec' : Decoder (pairProblem b m T hk))
    (V : Matrix (Qubit m T → F2) (F2 × F2) ℂ) :
    Matrix (F2 × F2) (F2 × F2) ℂ →ₗ[ℂ] Matrix (F2 × F2 × F2) (F2 × F2 × F2) ℂ :=
  ∑ E, (openWeight m T p E : ℂ) • (gadgetMap dec dec' E ∘ₗ sandwich V V)

/-- **Merge and split is the ideal measurement followed by random logical flips**, whose law does
not depend on the state. -/
theorem logicalMeasurement_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {hk : k < m}
    (dec : Decoder (surgeryProblem b.other m T k)) (dec' : Decoder (pairProblem b m T hk))
    {V : Matrix (Qubit m T → F2) (F2 × F2) ℂ} (hV : IsEncoder b m T k V) :
    logicalMeasurement p dec dec' V = (∑ E, (openWeight m T p E : ℂ) •
      flipMap (surgeryRest dec E 0) (surgeryRest dec E 1) (pairRest dec' E)
        (surgeryRest dec E 2)) ∘ₗ measureZZ := by
  rw [sum_smul_comp]
  refine sum_congr rfl fun E _ => ?_
  by_cases h : openWeight m T p E = 0
  · rw [h, Complex.ofReal_zero, zero_smul, zero_smul]
  · rw [gadgetMap_comp_encoder dec dec' hV (mem_ops_of_openWeight hp0 hp1 h)]

/-- **Merge and split is close to the ideal measurement in the diamond norm.** The bound is twice
the bound of `traceDistance_decodedOutput_le`. -/
theorem diamondNorm_logicalMeasurement_sub_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 4900)
    (hk : k < m) {dec : Decoder (surgeryProblem b.other m T k)} (hdec : IsSurgeryDecoder p dec)
    {dec' : Decoder (pairProblem b m T hk)} (hdec' : IsPairDecoder p dec')
    {V : Matrix (Qubit m T → F2) (F2 × F2) ℂ} (hV : IsEncoder b m T k V) :
    diamondNorm (logicalMeasurement p dec dec' V - measureZZ) ≤ 2 *
      (5 * (T + 2) * (m + 1) * √(p * 980) ^ (k + 1) / (1 - √(p * 980)) +
      5 * (T + 2) * (m + 1) * √(p * 980) ^ (m - k) / (1 - √(p * 980)) +
      (5 * (m + 1) * √(p * 980) ^ (T + 1) / (1 - √(p * 980)) +
        5 * (m + 1) * √(p * 980) ^ min (k + 1) (m - k) / (1 - √(p * 980))) +
      4 * (T + 2) * (m + 1) * √(p * 4900) ^ (m + 1) / (1 - √(p * 4900))) := by
  classical
  have hp1 : p ≤ 1 := by linarith
  have hw := isLocalStochastic_openWeight (m := m) (T := T) hp.le hp1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (eventProb_rest_le hp hp0 hk hdec hdec') two_pos.le)
  set Φ : Finset (openCircuit m T).Mech → Matrix (F2 × F2 × F2) (F2 × F2 × F2) ℂ →ₗ[ℂ]
    Matrix (F2 × F2 × F2) (F2 × F2 × F2) ℂ := fun E => flipMap (surgeryRest dec E 0)
      (surgeryRest dec E 1) (pairRest dec' E) (surgeryRest dec E 2) with hΦ
  have hsub : logicalMeasurement p dec dec' V - measureZZ =
      ∑ E, (openWeight m T p E : ℂ) • (Φ E ∘ₗ measureZZ - measureZZ) := by
    simp only [smul_sub, sum_sub_distrib]
    rw [logicalMeasurement_eq hp.le hp1 dec dec' hV, sum_smul_comp, ← sum_smul,
      ← Complex.ofReal_sum, hw.sum_eq_one, Complex.ofReal_one, one_smul]
  have hmeas : diamondNorm measureZZ ≤ 1 := diamondNorm_map_le_one isTP_measureZZKraus
  have hterm : ∀ E, diamondNorm (Φ E ∘ₗ measureZZ - measureZZ) ≤
      if ¬ (surgeryRest dec E = 0 ∧ pairRest dec' E = 0) then 2 else 0 := by
    intro E
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      have h3 : Φ E = LinearMap.id := by
        rw [hΦ]
        simp only [h1, h2]
        exact flipMap_zero
      rw [h3, LinearMap.id_comp, sub_self, diamondNorm_zero]
    · have h1 : diamondNorm (Φ E) ≤ 1 := by
        rw [hΦ]
        simp only [flipMap_eq]
        exact diamondNorm_map_le_one (isTP_flipOp _ _ _ _)
      have h2 := diamondNorm_sub_le (Φ E ∘ₗ measureZZ) measureZZ
      have h3 := diamondNorm_comp_le (Φ E) measureZZ
      have h4 : diamondNorm (Φ E) * diamondNorm measureZZ ≤ 1 :=
        
        (mul_le_mul h1 hmeas (diamondNorm_nonneg _) one_pos.le).trans_eq (one_mul 1)
      linarith
  rw [hsub]
  refine (diamondNorm_sum_le _ _).trans ?_
  rw [← sum_filter_eq_eventProb, mul_sum, sum_filter]
  refine sum_le_sum fun E _ => ?_
  rw [diamondNorm_smul, Complex.norm_real, Real.norm_of_nonneg (hw.nonneg E)]
  refine (mul_le_mul_of_nonneg_left (hterm E) (hw.nonneg E)).trans_eq ?_
  split_ifs
  · exact mul_zero _
  · exact mul_comm _ _

end FowlerCircuit
