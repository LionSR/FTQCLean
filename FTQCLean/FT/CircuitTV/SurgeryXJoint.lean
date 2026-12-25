/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.HDual
import FTQCLean.FT.CircuitTV.SurgeryJoint

/-!
# `X ⊗ X` lattice surgery with in-flight readout, by Hadamard duality

The Hadamard dual of the merge-and-split circuit of `FT/CircuitTV/Surgery.lean`: every
preparation, `CNOT` and measurement is conjugated by Hadamards. The patches then carry the code
with the roles of `X` and `Z` exchanged; the seam qubits start in `|0⟩`, the seam checks that
switch on at the merge are `X`-type, their first outcomes give the logical `X ⊗ X` of the two
patches, and all data are read out in the `X` basis at the end. The dual circuit has the
detector error model of the original (`TVExtraction.dem_circHT`), so the joint law of the
in-flight `X ⊗ X` outcome and the final `X_A`, `X_B` is ideal up to the same cluster bound with
distance `min(d, m1 - m0 + 1)`.

## Main results

* `TVSurgery.surgeryXJoint_decoded_tv_le`: the threshold bound for the joint law.
* `TVSurgery.surgeryXJoint_threshold`: the threshold theorem from the dual seam input (patches in
  `|+…+⟩`, seam in `|0⟩`).
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect CircuitSurgery

namespace TVSurgery

/-- **The threshold bound for the joint logical law of `X ⊗ X` lattice surgery.** -/
theorem surgeryXJoint_decoded_tv_le (d m0 m1 T : ℕ) (hd : 1 ≤ d) (h01 : m0 ≤ m1) (h1T : m1 ≤ T)
    (A : LinearCode F2 (RQ (2 * d + 1) d))
    (hZA : ∀ b ∉ mergeB d, (rectSched (2 * d + 1) d).hZ b ∈ A.dual) (hzLA : zZZ d ∈ A.dual)
    (hzA : zrow (2 * d + 1) d 0 ∈ A.dual) (hzB : zrow (2 * d + 1) d (2 * d) ∈ A.dual)
    {dec : Decoder (dem (circHT (surgSched d m0 m1 T))
      (detectorsHTM (surgSched d m0 m1 T) (surgE d m0 m1 T) (surgW d m0 m1 T ⟨m0, by omega⟩))
      (faultModelHT (surgSched d m0 m1 T)))} (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin (rectSched (2 * d + 1) d).nZ → F2) (o₀ : Fin 3 → F2),
      ∀ {ψ : (Qb (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d) T → F2) → ℂ},
        ψ ∈ (stateHCode (S := rectSched (2 * d + 1) d) (T := T) A).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
            (rectSched (2 * d + 1) d).nZ 4 T) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circHT (surgSched d m0 m1 T))
              (detectorsHTM (surgSched d m0 m1 T) (surgE d m0 m1 T)
                (surgW d m0 m1 T ⟨m0, by omega⟩))
              (faultModelHT (surgSched d m0 m1 T)) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) w) (liftIdeal (PostSelect.dirac o₀)) ≤
            (Fintype.card (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
                (rectSched (2 * d + 1) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ min d (m1 - m0 + 1) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  tvMH_decoded_tv_le A surg_isSub (surgE d m0 m1 T) surg_constAt (surg_detCond A hZA) _
    (surgW_detCond hd h01 h1T A hzLA hzA hzB) card_sX_le card_sZ_le (by omega)
    (distGE_surgJoint hd h01 h1T) hdec

/-- The dual seam input: the patches in `|+…+⟩`, the seam in `|0⟩`. -/
noncomputable abbrev seamStateH (d T : ℕ) :
    (Qb (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d) T → F2) → ℂ :=
  cssZeroState (inputHCSS (S := rectSched (2 * d + 1) d) (T := T) (seamCode d))

/-- The joint law of `X ⊗ X` surgery from the dual seam input, decoded by minimum weight. -/
theorem surgeryXJoint_seam_minWeight_tv_le (d m0 m1 T : ℕ) (hd : 1 ≤ d) (h01 : m0 ≤ m1)
    (h1T : m1 ≤ T) :
    ∃ (d₀ : Fin (T + 2) × Fin (rectSched (2 * d + 1) d).nZ → F2) (o₀ : Fin 3 → F2),
      ∀ {w : Finset (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
          (rectSched (2 * d + 1) d).nZ 4 T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
        statDist (mixedDecodedOutLaw (circHT (surgSched d m0 m1 T))
            (detectorsHTM (surgSched d m0 m1 T) (surgE d m0 m1 T)
              (surgW d m0 m1 T ⟨m0, by omega⟩))
            (faultModelHT (surgSched d m0 m1 T))
            (dem (circHT (surgSched d m0 m1 T))
              (detectorsHTM (surgSched d m0 m1 T) (surgE d m0 m1 T)
                (surgW d m0 m1 T ⟨m0, by omega⟩))
              (faultModelHT (surgSched d m0 m1 T))).minWeightDecoder d₀
            (Matrix.vecMulVec (seamStateH d T) (star (seamStateH d T))) w)
            (liftIdeal (PostSelect.dirac o₀)) ≤
          (Fintype.card (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
              (rectSched (2 * d + 1) d).nZ 4 T) : ℝ) /
              (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
            (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ min d (m1 - m0 + 1) /
            (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  have hrow : ∀ i : ℕ, i ≠ d → zrow (2 * d + 1) d i ∈ (seamCode d).dual := fun i hi =>
    mem_dual_seamCode fun q hq => by simp only [zrow]; exact ite_eq_right fun h => by omega
  obtain ⟨d₀, o₀, h⟩ := surgeryXJoint_decoded_tv_le d m0 m1 T hd h01 h1T (seamCode d)
    (fun b hb => mem_dual_seamCode (hZ_seam hb)) (mem_dual_seamCode (zZZ_seam hd))
    (hrow 0 (by omega)) (hrow (2 * d) (by omega))
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving
  exact ⟨d₀, o₀, fun hw hp hpt =>
    h (cssZeroState_mem_zeroCodeSpace _) (cssZeroState_norm _) hw hp hpt⟩

/-- **The threshold theorem for the joint logical law of `X ⊗ X` lattice surgery.** -/
theorem surgeryXJoint_threshold {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ (d₀ : Fin (3 * d + 2) × Fin (rectSched (2 * d + 1) d).nZ → F2) (o₀ : Fin 3 → F2),
        ∀ {w : Finset (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
            (rectSched (2 * d + 1) d).nZ 4 (3 * d)) → ℝ},
          IsLocalStochastic w (fun _ => p) →
          statDist (mixedDecodedOutLaw (circHT (surgSched d d (2 * d) (3 * d)))
              (detectorsHTM (surgSched d d (2 * d) (3 * d)) (surgE d d (2 * d) (3 * d))
                (surgW d d (2 * d) (3 * d) ⟨d, by omega⟩))
              (faultModelHT (surgSched d d (2 * d) (3 * d)))
              (dem (circHT (surgSched d d (2 * d) (3 * d)))
                (detectorsHTM (surgSched d d (2 * d) (3 * d)) (surgE d d (2 * d) (3 * d))
                  (surgW d d (2 * d) (3 * d) ⟨d, by omega⟩))
                (faultModelHT (surgSched d d (2 * d) (3 * d)))).minWeightDecoder d₀
              (Matrix.vecMulVec (seamStateH d (3 * d)) (star (seamStateH d (3 * d)))) w)
              (liftIdeal (PostSelect.dirac o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := RotatedMemory.eventually_cubic_bound_le' (K := 840) (by norm_num) hp0 hp hε
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨hd1, hN⟩ := hD d hd
  obtain ⟨d₀, o₀, h⟩ := surgeryXJoint_seam_minWeight_tv_le d d (2 * d) (3 * d) hd1 (by omega)
    (by omega)
  refine ⟨d₀, o₀, fun hw => ?_⟩
  have h' := h hw hp0 hp
  rw [show min d (2 * d - d + 1) = d by omega] at h'
  exact h'.trans (hN _ (card_mech_surgTV_le d))

end TVSurgery
