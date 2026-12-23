/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.BornRealistic

/-!
# Weighted matching for the surface code, and the measured readouts

`RealisticThreshold.lean` proves a threshold of at least `3 / 2000` for minimum-weight matching and
the syndrome extraction circuit of `1009.3686`, Fig. 1. This file uses matching with weights that
depend on the type of the line, and obtains a threshold of at least `1.66 · 10⁻³` for the same
circuit and the same noise.

It also states the bounds for weighted matching for the measured outcomes of the noisy circuits, by
the Born rule: for the circuit of `1009.3686` with `p ≤ 1.66 · 10⁻³`, and for the circuit drawn in
Fowler `1206.0800`, Fig. 2, with `p ≤ 1.03 · 10⁻³`.

## Main definitions

* `PlanarCode.nondemolitionWeight`, `PlanarCode.nondemolitionWeightX`: the numbers `y` in the
  weights `- log y` of the lines for the circuit of `1009.3686`.

## Main results

* `PlanarCode.prob_nondemolition_weighted_le`, `PlanarCode.tendsto_prob_nondemolition_weighted`:
  **the threshold `1.66 · 10⁻³`** for the circuit of `1009.3686`.
* `PlanarCode.prob_wrong_readoutZ_nondemolition_weighted_le`,
  `PlanarCode.prob_wrong_readoutX_nondemolition_weighted_le`: the measured readouts.
* `PlanarCode.prob_wrong_readoutZ_standard_le`, `PlanarCode.prob_wrong_readoutX_standard_le`: **the
  measured readouts for the circuit of `1206.0800`, Fig. 2**.
-/

open Finset Matrix

namespace PlanarCode

variable {m C T : ℕ}

/-! ### Weights for the circuit of `1009.3686` -/

/-- The numbers `y` in the weights `- log y` of the lines of the matching graph of the `Z`-checks,
for the circuit of `1009.3686`, Fig. 1. -/
noncomputable def nondemolitionWeight : LineKind → Bool → ℝ
  | .h, _ => 7 / 100
  | .v, _ => 9 / 200
  | .s, false => 3 / 50
  | .s, true => 13 / 200
  | .hs, _ => 3 / 100
  | .vs, _ => 1 / 25
  | .ds, _ => 3 / 100

/-- The numbers `y` in the weights `- log y` of the lines of the matching graph of the `X`-checks,
for the circuit of `1009.3686`, Fig. 1. -/
noncomputable def nondemolitionWeightX : LineKind → Bool → ℝ
  | .h, _ => 9 / 200
  | .v, _ => 7 / 100
  | .s, false => 3 / 50
  | .s, true => 13 / 200
  | .hs, false => 1 / 25
  | .hs, true => 1 / 20
  | .vs, _ => 3 / 100
  | .ds, _ => 3 / 100

theorem isAdmissible_zRate_nondemolition_weighted :
    IsAdmissible (zRate .nondemolition) nondemolitionWeight (166 / 100000) (499 / 500) := by
  constructor
  · intro k x
    cases k <;> cases x <;> norm_num [nondemolitionWeight]
  · intro k x
    cases k <;> cases x <;> norm_num [nondemolitionWeight]
  · intro k x
    cases k <;> cases x <;>
      norm_num [pathCost, zRate, Cycle.nondemolition, nondemolitionWeight]
  · norm_num
  · norm_num [bulkSum, pathCost, zRate, Cycle.nondemolition, nondemolitionWeight]
  · norm_num [edgeSum, pathCost, zRate, Cycle.nondemolition, nondemolitionWeight]

theorem isAdmissible_xRate_nondemolition_weighted :
    IsAdmissible (xRate .nondemolition) nondemolitionWeightX (166 / 100000) (499 / 500) := by
  constructor
  · intro k x
    cases k <;> cases x <;> norm_num [nondemolitionWeightX]
  · intro k x
    cases k <;> cases x <;> norm_num [nondemolitionWeightX]
  · intro k x
    cases k <;> cases x <;>
      norm_num [pathCost, xRate, Cycle.nondemolition, nondemolitionWeightX]
  · norm_num
  · norm_num [bulkSum, pathCost, xRate, Cycle.nondemolition, nondemolitionWeightX]
  · norm_num [edgeSum, pathCost, xRate, Cycle.nondemolition, nondemolitionWeightX]

open Classical in
/-- **Surface code with the circuit of `1009.3686` and weighted matching, `p ≤ 1.66 · 10⁻³`.** Every
operation of the circuit fails with probability `p`. Then the probability that the logical `Z`
readout or the logical `X` readout is wrong after the correction decreases exponentially with the
number of rows and columns of the code. -/
theorem prob_nondemolition_weighted_le
    (O : ParallelSched.Serialization (Data m C) (XCheck m C) (ZCheck m C) T)
    (hm : 1 ≤ m) (hC : 1 ≤ C) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 166 / 100000)
    {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsLeastWeightMatching ends vtx (lineCost nondemolitionWeight) dec)
    {decX : (Fin (T + 1) × XCheck m C → F2) → Finset (Line C m T)}
    (hdecX : Fowler.IsLeastWeightMatching endsX vtxX (lineCost nondemolitionWeightX) decX) :
    ∑ Φ with Fails O .nondemolition dec Φ ∨ FailsX O .nondemolition decX Φ,
        noise .nondemolition p Φ ≤
      16000 * (T + 1) *
        ((m + 1) * (499 / 500) ^ (C + 1) + (C + 1) * (499 / 500) ^ (m + 1)) := by
  have h := prob_fails_or_failsX_le O .nondemolition hm hC
    isAdmissible_zRate_nondemolition_weighted isAdmissible_xRate_nondemolition_weighted hp0 hp
    (by linarith) hdec hdecX
  refine h.trans_eq ?_
  norm_num

open Classical in
/-- **Weighted matching has a threshold of at least `1.66 · 10⁻³` for the circuit of `1009.3686`**:
for `p ≤ 1.66 · 10⁻³` the probability that one of the two logical readouts is wrong tends to zero
with the size of the code. -/
theorem tendsto_prob_nondemolition_weighted {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 166 / 100000)
    (O : ∀ n, ParallelSched.Serialization (Data (n + 1) (n + 1)) (XCheck (n + 1) (n + 1))
      (ZCheck (n + 1) (n + 1)) (n + 1))
    (dec : ∀ n, (Fin (n + 1 + 1) × ZCheck (n + 1) (n + 1) → F2) →
      Finset (Line (n + 1) (n + 1) (n + 1)))
    (hdec : ∀ n, Fowler.IsLeastWeightMatching ends vtx (lineCost nondemolitionWeight) (dec n))
    (decX : ∀ n, (Fin (n + 1 + 1) × XCheck (n + 1) (n + 1) → F2) →
      Finset (Line (n + 1) (n + 1) (n + 1)))
    (hdecX : ∀ n, Fowler.IsLeastWeightMatching endsX vtxX (lineCost nondemolitionWeightX)
      (decX n)) :
    Filter.Tendsto (fun n => ∑ Φ with Fails (O n) .nondemolition (dec n) Φ ∨
      FailsX (O n) .nondemolition (decX n) Φ, noise .nondemolition p Φ)
      Filter.atTop (nhds 0) :=
  squeeze_zero (fun n => sum_nonneg fun Φ _ =>
      (isLocalStochastic_noise .nondemolition hp0 (by linarith)).nonneg Φ)
    (fun n => prob_nondemolition_weighted_le (O n) (Nat.succ_pos n) (Nat.succ_pos n) hp0 hp
      (hdec n) (hdecX n))
    (tendsto_bound (by norm_num) (by norm_num) _)

/-! ### The measured readouts -/

section Born

variable (O : ParallelSched.Serialization (Data m C) (XCheck m C) (ZCheck m C) T) (cyc : Cycle)
variable {ψ : (Qubit m C T → F2) → ℂ} {p p₀ G : ℝ} {y : LineKind → Bool → ℝ}

/-- **The measured logical `Z` readout** is wrong after the correction by a matching of least weight
with at most the probability of `prob_fails_weighted_le`, if the weights are admissible. -/
theorem prob_wrong_readoutZ_weighted_le (hm : 1 ≤ m) (hW : IsAdmissible (zRate cyc) y p₀ G)
    (hp0 : 0 ≤ p) (hp : p ≤ p₀) {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsLeastWeightMatching ends vtx (lineCost y) dec)
    (hψ : ψ ∈ (inputState m C T).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity ends IsLeft (dec x.1) ≠ 0, outcomeLaw O cyc p ψ x ≤
      32 * ((m + 1) * (T + 1)) * G ^ (C + 1) / (1 - G) := by
  classical
  rw [prob_wrong_readoutZ_eq O cyc p dec hψ hnorm]
  exact prob_fails_weighted_le O cyc hm hW hp0 hp hdec

/-- **The measured logical `X` readout** is wrong after the correction by a matching of least weight
with at most the probability of `prob_failsX_weighted_le`, if the weights are admissible. -/
theorem prob_wrong_readoutX_weighted_le (hC : 1 ≤ C) (hW : IsAdmissible (xRate cyc) y p₀ G)
    (hp0 : 0 ≤ p) (hp : p ≤ p₀) {dec : (Fin (T + 1) × XCheck m C → F2) → Finset (Line C m T)}
    (hdec : Fowler.IsLeastWeightMatching endsX vtxX (lineCost y) dec)
    (hψ : ψ ∈ (inputStateX m C T).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity endsX IsLeft (dec x.1) ≠ 0, outcomeLawX O cyc p ψ x ≤
      32 * ((C + 1) * (T + 1)) * G ^ (m + 1) / (1 - G) := by
  classical
  rw [prob_wrong_readoutX_eq O cyc p dec hψ hnorm]
  exact prob_failsX_weighted_le O cyc hC hW hp0 hp hdec

/-- The measured logical `Z` readout for the circuit of `1009.3686`, Fig. 1, weighted matching and
`p ≤ 1.66 · 10⁻³`. -/
theorem prob_wrong_readoutZ_nondemolition_weighted_le (hm : 1 ≤ m) (hp0 : 0 ≤ p)
    (hp : p ≤ 166 / 100000) {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsLeastWeightMatching ends vtx (lineCost nondemolitionWeight) dec)
    (hψ : ψ ∈ (inputState m C T).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity ends IsLeft (dec x.1) ≠ 0,
        outcomeLaw O .nondemolition p ψ x ≤
      16000 * ((m + 1) * (T + 1)) * (499 / 500) ^ (C + 1) :=
  (prob_wrong_readoutZ_weighted_le O .nondemolition hm isAdmissible_zRate_nondemolition_weighted
    hp0 hp hdec hψ hnorm).trans_eq (by ring)

/-- The measured logical `X` readout for the circuit of `1009.3686`, Fig. 1, weighted matching and
`p ≤ 1.66 · 10⁻³`. -/
theorem prob_wrong_readoutX_nondemolition_weighted_le (hC : 1 ≤ C) (hp0 : 0 ≤ p)
    (hp : p ≤ 166 / 100000) {dec : (Fin (T + 1) × XCheck m C → F2) → Finset (Line C m T)}
    (hdec : Fowler.IsLeastWeightMatching endsX vtxX (lineCost nondemolitionWeightX) dec)
    (hψ : ψ ∈ (inputStateX m C T).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity endsX IsLeft (dec x.1) ≠ 0,
        outcomeLawX O .nondemolition p ψ x ≤
      16000 * ((C + 1) * (T + 1)) * (499 / 500) ^ (m + 1) :=
  (prob_wrong_readoutX_weighted_le O .nondemolition hC isAdmissible_xRate_nondemolition_weighted
    hp0 hp hdec hψ hnorm).trans_eq (by ring)

/-- **The measured logical `Z` readout for the circuit of `1206.0800`, Fig. 2, and
`p ≤ 1.03 · 10⁻³`.** The data qubits start in the logical state `|0⟩`, every operation of the
circuit fails with probability `p`, and all data qubits are measured in the `Z` basis. The logical
readout, corrected by weighted matching, is wrong with a probability that decreases exponentially
with the number of columns. -/
theorem prob_wrong_readoutZ_standard_le (hm : 1 ≤ m) (hp0 : 0 ≤ p) (hp : p ≤ 103 / 100000)
    {dec : (Fin (T + 1) × ZCheck m C → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsLeastWeightMatching ends vtx (lineCost standardWeight) dec)
    (hψ : ψ ∈ (inputState m C T).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity ends IsLeft (dec x.1) ≠ 0,
        outcomeLaw O .standard p ψ x ≤
      32000 / 3 * ((m + 1) * (T + 1)) * (997 / 1000) ^ (C + 1) :=
  (prob_wrong_readoutZ_weighted_le O .standard hm isAdmissible_zRate_standard hp0 hp hdec hψ
    hnorm).trans_eq (by ring)

/-- **The measured logical `X` readout for the circuit of `1206.0800`, Fig. 2, and
`p ≤ 1.03 · 10⁻³`.** The data qubits start in the logical state `|+⟩` and are measured in the `X`
basis at the end. -/
theorem prob_wrong_readoutX_standard_le (hC : 1 ≤ C) (hp0 : 0 ≤ p) (hp : p ≤ 103 / 100000)
    {dec : (Fin (T + 1) × XCheck m C → F2) → Finset (Line C m T)}
    (hdec : Fowler.IsLeastWeightMatching endsX vtxX (lineCost standardWeightX) dec)
    (hψ : ψ ∈ (inputStateX m C T).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) :
    ∑ x with x.2 () + Fowler.leftParity endsX IsLeft (dec x.1) ≠ 0,
        outcomeLawX O .standard p ψ x ≤
      32000 / 3 * ((C + 1) * (T + 1)) * (997 / 1000) ^ (m + 1) :=
  (prob_wrong_readoutX_weighted_le O .standard hC isAdmissible_xRate_standard hp0 hp hdec hψ
    hnorm).trans_eq (by ring)

end Born

end PlanarCode
