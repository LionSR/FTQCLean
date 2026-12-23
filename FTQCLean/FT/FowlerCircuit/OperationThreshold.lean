/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.OperationRates
import FTQCLean.FT.FowlerCircuit.ProductPreparation

/-!
# A criterion for exponentially small failure probabilities for separate rates of the operations

The circuit of `1009.3686`, Fig. 1, is run for `T` rounds with the same ancillas. It starts in a
product state, and every operation is noisy, with separate failure probabilities for gates, idle
steps, measurements and preparations and with two kinds of failing measurements
(`OperationNoise.lean`). This file proves that the probability of a wrong logical readout decreases
exponentially with the size of the code if the sum of `b / (1 + b)` over the lines at every vertex
of the matching graph is less than one, where `b = r / y + y` for a line of rate `r` and weight
`- log y`. The probabilities of the measured outcomes follow the Born rule.

The decoder finds a matching of least weight in the graph with lines over two rounds. If no
misreports occur, the decoder may leave out these lines.

## Main definitions

* `PlanarCode.OpRates.outcomeLaw`, `PlanarCode.OpRates.outcomeLawX`: the joint distribution of the
  detection events and of the logical readout of the noisy circuit.

## Main results

* `PlanarCode.OpRates.prob_wrong_readout_le`, `PlanarCode.OpRates.prob_wrong_readoutX_le`: **the
  failure probability of the two logical readouts** under the condition `IsAdmissibleFull`.
* `PlanarCode.OpRates.prob_wrong_readout_of_misread_eq_zero_le`,
  `PlanarCode.OpRates.prob_wrong_readoutX_of_misread_eq_zero_le`: the same for decoders without the
  lines over two rounds, if no misreports occur.
-/

open Matrix FlatCircuit Finset ParallelSched

namespace PlanarCode

variable {m C T : ℕ}
variable (O : Serialization (Data m C) (XCheck m C) (ZCheck m C) T)

namespace OpRates

variable (e : OpRates)

/-! ### The distribution of the outcomes -/

/-- The joint distribution of the detection events of the `Z`-checks and of the logical `Z` readout
of the noisy circuit on the input state `ψ`. The errors are drawn from the noise with the rates `e`,
and the measured values follow the Born rule. -/
noncomputable def outcomeLaw (ψ : (QubitR m C → F2) → ℂ)
    (x : (Fin (T + 1) × ZCheck m C → F2) × (Unit → F2)) : ℝ :=
  noisyDetObsProb (circuitR O .Z) (detectorsR O) (opFaultModel O .Z .X)
    (fun f => e.noise .X (F2.support (ι := OpFault m C T) f)) (Matrix.vecMulVec ψ (star ψ)) x

/-- The joint distribution of the detection events of the `X`-checks and of the logical `X` readout
of the noisy circuit on the input state `ψ`. -/
noncomputable def outcomeLawX (ψ : (QubitR m C → F2) → ℂ)
    (x : (Fin (T + 1) × XCheck m C → F2) × (Unit → F2)) : ℝ :=
  noisyDetObsProb (circuitR O .X) (detectorsRX O) (opFaultModel O .X .Z)
    (fun f => e.noise .Z (F2.support (ι := OpFault m C T) f)) (Matrix.vecMulVec ψ (star ψ)) x

/-! ### Failure of the readouts -/

/-- The flips of the measurement record when the errors `Φ` happen. -/
noncomputable def recordFlips (τ σ : SinglePauliType) (Φ : Finset (OpFault m C T)) :
    Fin (circuitR O τ).numMeas → F2 :=
  (circuitR O τ).recordShift ((opFaultModel O τ σ).combinedPauli Φ)
    ((opFaultModel O τ σ).combinedRo Φ)

/-- The detection events and the logical readout for the errors `Φ` are given by the lines with an
odd number of errors, if this is so for every single error. -/
theorem mulVec_recordFlips {τ σ : SinglePauliType} {D : Type*} [Fintype D]
    (δ : DetectorData (circuitR O τ) D Unit) {m' C' : ℕ}
    {E : Line m' C' T → Vertex m' C' T × Vertex m' C' T} {vt : D → Vertex m' C' T}
    {f : OpFault m C T → Option (FullLine m' C' T)}
    (h : ∀ μ : OpFault m C T, (∀ d, (dem (circuitR O τ) δ (opFaultModel O τ σ)).H d μ =
        (f μ).elim 0 fun e => Fowler.lineInc (fullEnds E) e (vt d)) ∧
      ∀ u, (dem (circuitR O τ) δ (opFaultModel O τ σ)).L u μ =
        (f μ).elim 0 fun e => ∑ v with IsLeft v, Fowler.lineInc (fullEnds E) e v)
    (Φ : Finset (OpFault m C T)) :
    δ.det *ᵥ recordFlips O τ σ Φ =
        Fowler.lineSyndrome (fullEnds E) vt (Fowler.oddLines f Φ) ∧
      (δ.obs *ᵥ recordFlips O τ σ Φ) () =
        Fowler.leftParity (fullEnds E) IsLeft (Fowler.oddLines f Φ) := by
  constructor
  · funext d
    have h1 : (δ.det *ᵥ recordFlips O τ σ Φ) d =
        ∑ μ ∈ Φ, (δ.det *ᵥ (opFaultModel O τ σ).flipVec μ) d :=
      Fowler.mulVec_recordShift_apply (opFaultModel O τ σ) _ Φ d
    refine h1.trans ((sum_congr rfl fun μ _ => ?_).trans (Fowler.sum_elim_eq_sum_oddLines _ _ _))
    exact (dem_H_apply _ δ (opFaultModel O τ σ) d μ).symm.trans ((h μ).1 d)
  · have h1 : (δ.obs *ᵥ recordFlips O τ σ Φ) () =
        ∑ μ ∈ Φ, (δ.obs *ᵥ (opFaultModel O τ σ).flipVec μ) () :=
      Fowler.mulVec_recordShift_apply (opFaultModel O τ σ) _ Φ ()
    refine h1.trans ((sum_congr rfl fun μ _ => ?_).trans (Fowler.sum_elim_eq_sum_oddLines _ _ _))
    exact (dem_L_apply _ δ (opFaultModel O τ σ) () μ).symm.trans ((h μ).2 ())

variable {e} {g i f s q z G : ℝ} {y : LineKind → Bool → ℝ} {ψ : (QubitR m C → F2) → ℂ}

/-- The probability of a wrong corrected logical `Z` readout as a sum over the sets of errors for
which the correction fails. -/
theorem prob_wrong_readout_eq_sum (guess : (Fin (T + 1) × ZCheck m C → F2) → F2)
    (hψ : ψ ∈ (productState m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + guess x.1 ≠ 0, e.outcomeLaw O ψ x =
      ∑ Φ : Finset (OpFault m C T) with guess ((detectorsR O).det *ᵥ recordFlips O .Z .X Φ) ≠
        ((detectorsR O).obs *ᵥ recordFlips O .Z .X Φ) (), e.noise .X Φ :=
  prob_wrong_readout_eq (circuitR O .Z) (detectorsR O) (opFaultModel O .Z .X) (e.noise .X) _
    (cleanDetObsProb_productState O hψ hnorm) guess _
    (hf := fun _ => instDecidableNot) fun _ => Iff.rfl

/-- The probability of a wrong corrected logical `X` readout as a sum over the sets of errors for
which the correction fails. -/
theorem prob_wrong_readoutX_eq_sum (guess : (Fin (T + 1) × XCheck m C → F2) → F2)
    (hψ : ψ ∈ (productStateX m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + guess x.1 ≠ 0, e.outcomeLawX O ψ x =
      ∑ Φ : Finset (OpFault m C T) with guess ((detectorsRX O).det *ᵥ recordFlips O .X .Z Φ) ≠
        ((detectorsRX O).obs *ᵥ recordFlips O .X .Z Φ) (), e.noise .Z Φ :=
  prob_wrong_readout_eq (circuitR O .X) (detectorsRX O) (opFaultModel O .X .Z) (e.noise .Z) _
    (cleanDetObsProb_productStateX O hψ hnorm) guess _
    (hf := fun _ => instDecidableNot) fun _ => Iff.rfl

/-- The probability of a wrong readout is not negative. -/
theorem prob_wrong_readout_nonneg (he : e.IsValid) (guess : (Fin (T + 1) × ZCheck m C → F2) → F2)
    (hψ : ψ ∈ (productState m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    0 ≤ ∑ x with x.2 () + guess x.1 ≠ 0, e.outcomeLaw O ψ x := by
  rw [prob_wrong_readout_eq_sum O guess hψ hnorm]
  exact sum_nonneg fun Φ _ => (isLocalStochastic_noise he).nonneg Φ

/-- The probability of a wrong readout is not negative. -/
theorem prob_wrong_readoutX_nonneg (he : e.IsValid)
    (guess : (Fin (T + 1) × XCheck m C → F2) → F2)
    (hψ : ψ ∈ (productStateX m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    0 ≤ ∑ x with x.2 () + guess x.1 ≠ 0, e.outcomeLawX O ψ x := by
  rw [prob_wrong_readoutX_eq_sum O guess hψ hnorm]
  exact sum_nonneg fun Φ _ => (isLocalStochastic_noise he).nonneg Φ

/-! ### The criterion -/

/-- **The failure probability of the logical `Z` readout.** The circuit starts in the product state
with `|0⟩` on all data qubits, every operation fails with the probability given by `e`, and all data
qubits are measured in the `Z` basis at the end. The decoder finds a matching of least weight. If
the bounds for the rates and the weights of the lines satisfy `IsAdmissibleFull`, then the corrected
readout is wrong with probability at most `32 (m + 1) (T + 1) G ^ (C + 1) / (1 - G)`. -/
theorem prob_wrong_readout_le (hm : 1 ≤ m) (he : e.IsValid) (hb : e.IsBounded g i f s q)
    (hi : i ≤ 6 / 5 * g) (hW : IsAdmissibleFull (zLineRate g i f s) y q z G)
    {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (FullLine m C T)}
    (hdec : Fowler.IsLeastWeightMatching (fullEnds ends) vtx (fullCost y z) dec)
    (hψ : ψ ∈ (productState m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity (fullEnds ends) IsLeft (dec x.1) ≠ 0,
        e.outcomeLaw O ψ x ≤
      32 * ((m + 1) * (T + 1)) * G ^ (C + 1) / (1 - G) := by
  classical
  rw [prob_wrong_readout_eq_sum O (fun d => Fowler.leftParity (fullEnds ends) IsLeft (dec d))
    hψ hnorm]
  refine prob_decodingFailure_full_le hW (Or.inl rfl) left_or_right_or_vtx not_isLeft_vtx
    not_isRight_vtx (isLocalStochastic_noise he) (rate_nonneg he) (f := OpFault.line)
    (sum_rate_line_le hm he hb hi) (sum_rate_longLine_le hb.misread_le) hdec _ fun Φ hΦ => ?_
  obtain ⟨h1, h2⟩ := mulVec_recordFlips O (detectorsR O) (dem_opFaultModel_eq O) Φ
  rwa [h1, h2] at hΦ

/-- **The failure probability of the logical `X` readout.** The circuit starts in the product state
with `|+⟩` on all data qubits, and all data qubits are measured in the `X` basis at the end. -/
theorem prob_wrong_readoutX_le (hC : 1 ≤ C) (he : e.IsValid) (hb : e.IsBounded g i f s q)
    (hi : i ≤ 6 / 5 * g) (hW : IsAdmissibleFull (xLineRate g i f s) y q z G)
    {dec : (Fin (T + 1) × XCheck m C → F2) → Finset (FullLine C m T)}
    (hdec : Fowler.IsLeastWeightMatching (fullEnds endsX) vtxX (fullCost y z) dec)
    (hψ : ψ ∈ (productStateX m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity (fullEnds endsX) IsLeft (dec x.1) ≠ 0,
        e.outcomeLawX O ψ x ≤
      32 * ((C + 1) * (T + 1)) * G ^ (m + 1) / (1 - G) := by
  classical
  rw [prob_wrong_readoutX_eq_sum O (fun d => Fowler.leftParity (fullEnds endsX) IsLeft (dec d))
    hψ hnorm]
  refine prob_decodingFailure_full_le hW (Or.inr rfl) left_or_right_or_vtxX
    (fun d => not_isLeft_vtx _) (fun d => not_isRight_vtx _) (isLocalStochastic_noise he)
    (rate_nonneg he) (f := OpFault.lineX) (sum_rate_lineX_le hC he hb hi)
    (sum_rate_longLineX_le hb.misread_le) hdec _ fun Φ hΦ => ?_
  obtain ⟨h1, h2⟩ := mulVec_recordFlips O (detectorsRX O) (demX_opFaultModel_eq O) Φ
  rwa [h1, h2] at hΦ

/-- **The failure probability of the logical `Z` readout for a decoder without the lines over two
rounds.** If no misreports occur, one can take any small number `z` for the lines over two
rounds. -/
theorem prob_wrong_readout_of_misread_eq_zero_le (hm : 1 ≤ m) (he : e.IsValid)
    (hb : e.IsBounded g i f s 0) (hi : i ≤ 6 / 5 * g)
    (hW : IsAdmissibleFull (zLineRate g i f s) y 0 z G) (hz : ∀ x, z ≤ y .s x ^ 2)
    {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsLeastWeightMatching ends vtx (lineCost y) dec)
    (hψ : ψ ∈ (productState m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity ends IsLeft (dec x.1) ≠ 0, e.outcomeLaw O ψ x ≤
      32 * ((m + 1) * (T + 1)) * G ^ (C + 1) / (1 - G) := by
  have h := prob_wrong_readout_le O hm he hb hi hW
    (isLeastWeightMatching_fullEnds (Or.inl rfl) hW.pos hW.le_one hW.long_pos hz hdec) hψ hnorm
  simpa only [leftParity_map_inl] using h

/-- **The failure probability of the logical `X` readout for a decoder without the lines over two
rounds**, if no misreports occur. -/
theorem prob_wrong_readoutX_of_misread_eq_zero_le (hC : 1 ≤ C) (he : e.IsValid)
    (hb : e.IsBounded g i f s 0) (hi : i ≤ 6 / 5 * g)
    (hW : IsAdmissibleFull (xLineRate g i f s) y 0 z G) (hz : ∀ x, z ≤ y .s x ^ 2)
    {dec : (Fin (T + 1) × XCheck m C → F2) → Finset (Line C m T)}
    (hdec : Fowler.IsLeastWeightMatching endsX vtxX (lineCost y) dec)
    (hψ : ψ ∈ (productStateX m C).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity endsX IsLeft (dec x.1) ≠ 0, e.outcomeLawX O ψ x ≤
      32 * ((C + 1) * (T + 1)) * G ^ (m + 1) / (1 - G) := by
  have h := prob_wrong_readoutX_le O hC he hb hi hW
    (isLeastWeightMatching_fullEnds (Or.inr rfl) hW.pos hW.le_one hW.long_pos hz hdec) hψ hnorm
  simpa only [leftParity_map_inl] using h

end OpRates

end PlanarCode
