/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Depolarizing
import FTQCLean.FT.CircuitTV.SurgeryXJoint

/-!
# Lattice surgery under circuit-level depolarizing noise

The threshold theorems for lattice surgery (`FT/CircuitTV/Surgery.lean`,
`FT/CircuitTV/SurgeryJoint.lean`, `FT/CircuitTV/SurgeryXJoint.lean`) hold for every local
stochastic distribution of fault mechanisms. The time-varying circuit has the same fault
mechanisms as the memory circuit of its layout, so location-wise depolarizing noise
(`CSSExtraction.depolWeight`) is one of them.

## Main results

* `TVSurgery.surgeryTV_threshold_depol`: the `Z ⊗ Z` merge.
* `TVSurgery.surgeryJoint_threshold_depol`: the joint law of `Z ⊗ Z` and the patch logicals.
* `TVSurgery.surgeryXJoint_threshold_depol`: the joint law of `X ⊗ X` and the patch logicals.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect CircuitSurgery

namespace TVSurgery

/-- **The threshold theorem for the `Z ⊗ Z` merge under circuit-level depolarizing noise.** -/
theorem surgeryTV_threshold_depol {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ (d₀ : Fin (3 * d + 2) × Fin (rectSched (2 * d + 1) d).nZ → F2) (o₀ : Unit → F2),
          statDist (mixedDecodedOutLaw (circT (surgSched d d (2 * d) (3 * d)))
              (detectorsT (surgSched d d (2 * d) (3 * d)) (surgE d d (2 * d) (3 * d))
                (rMask ⟨d, by omega⟩ (mergeB d)))
              (faultModelT (surgSched d d (2 * d) (3 * d)))
              (memDemT (surgSched d d (2 * d) (3 * d)) (surgE d d (2 * d) (3 * d))
                (rMask ⟨d, by omega⟩ (mergeB d))).minWeightDecoder d₀
              (Matrix.vecMulVec (seamState d (3 * d)) (star (seamState d (3 * d))))
              (depolWeight (rectSched (2 * d + 1) d) (3 * d) p))
              (liftIdeal (PostSelect.dirac o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := surgeryTV_threshold hp0 hp hε
  exact ⟨D, fun d hd => let ⟨d₀, o₀, h⟩ := hD d hd
    ⟨d₀, o₀, h (isLocalStochastic_depolWeight hp0
      (hp.le.trans RotatedMemory.threshold_le_one))⟩⟩

/-- **The threshold theorem for the joint law of `Z ⊗ Z` and the patch logicals under
circuit-level depolarizing noise.** -/
theorem surgeryJoint_threshold_depol {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ (d₀ : Fin (3 * d + 2) × Fin (rectSched (2 * d + 1) d).nZ → F2) (o₀ : Fin 3 → F2),
          statDist (mixedDecodedOutLaw (circT (surgSched d d (2 * d) (3 * d)))
              (detectorsTM (surgSched d d (2 * d) (3 * d)) (surgE d d (2 * d) (3 * d))
                (surgW d d (2 * d) (3 * d) ⟨d, by omega⟩))
              (faultModelT (surgSched d d (2 * d) (3 * d)))
              (memDemTM (surgSched d d (2 * d) (3 * d)) (surgE d d (2 * d) (3 * d))
                (surgW d d (2 * d) (3 * d) ⟨d, by omega⟩)).minWeightDecoder d₀
              (Matrix.vecMulVec (seamState d (3 * d)) (star (seamState d (3 * d))))
              (depolWeight (rectSched (2 * d + 1) d) (3 * d) p))
              (liftIdeal (PostSelect.dirac o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := surgeryJoint_threshold hp0 hp hε
  exact ⟨D, fun d hd => let ⟨d₀, o₀, h⟩ := hD d hd
    ⟨d₀, o₀, h (isLocalStochastic_depolWeight hp0
      (hp.le.trans RotatedMemory.threshold_le_one))⟩⟩

/-- **The threshold theorem for the joint law of `X ⊗ X` and the patch logicals under
circuit-level depolarizing noise.** -/
theorem surgeryXJoint_threshold_depol {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ (d₀ : Fin (3 * d + 2) × Fin (rectSched (2 * d + 1) d).nZ → F2) (o₀ : Fin 3 → F2),
          statDist (mixedDecodedOutLaw (circHT (surgSched d d (2 * d) (3 * d)))
              (detectorsHTM (surgSched d d (2 * d) (3 * d)) (surgE d d (2 * d) (3 * d))
                (surgW d d (2 * d) (3 * d) ⟨d, by omega⟩))
              (faultModelHT (surgSched d d (2 * d) (3 * d)))
              (dem (circHT (surgSched d d (2 * d) (3 * d)))
                (detectorsHTM (surgSched d d (2 * d) (3 * d)) (surgE d d (2 * d) (3 * d))
                  (surgW d d (2 * d) (3 * d) ⟨d, by omega⟩))
                (faultModelHT (surgSched d d (2 * d) (3 * d)))).minWeightDecoder d₀
              (Matrix.vecMulVec (seamStateH d (3 * d)) (star (seamStateH d (3 * d))))
              (depolWeight (rectSched (2 * d + 1) d) (3 * d) p))
              (liftIdeal (PostSelect.dirac o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := surgeryXJoint_threshold hp0 hp hε
  exact ⟨D, fun d hd => let ⟨d₀, o₀, h⟩ := hD d hd
    ⟨d₀, o₀, h (isLocalStochastic_depolWeight hp0
      (hp.le.trans RotatedMemory.threshold_le_one))⟩⟩

end TVSurgery
