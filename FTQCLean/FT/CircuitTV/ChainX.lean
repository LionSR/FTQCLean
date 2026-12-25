/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Chain
import FTQCLean.FT.CircuitTV.HDual

/-!
# `X`-type lattice surgery on a chain of patches, by Hadamard duality

The Hadamard dual of the chain circuit of `FT/CircuitTV/Chain.lean`: every preparation, `CNOT`
and measurement is conjugated by Hadamards. The patches carry the code with `X` and `Z`
exchanged, the seams start in `|0⟩`, the seam checks switching on at a merge are `X`-type and their
first outcomes give the logical `X_{j-1} ⊗ X_j` of neighbouring patches; all data are read out in
the `X` basis. The dual circuit has the detector error model of the original
(`TVExtraction.dem_circHT`), so the joint law of all in-flight `X ⊗ X` outcomes and all final
patch logicals `X_j` is ideal up to the same cluster bound with distance `min(d, M)`.

## Main results

* `TVChain.chainX_decoded_tv_le`: the threshold bound for the joint law.
* `TVChain.chainX_threshold`, `TVChain.chainX_threshold_depol`: the threshold theorems for the
  simultaneous `X`-merge of all patches of a chain, from the dual seam input (patches in `|+…+⟩`,
  seams in `|0⟩`).
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut

namespace TVChain

/-- **The threshold bound for the joint law of `X`-type lattice surgery on a chain.** -/
theorem chainX_decoded_tv_le (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (hM : Windows k T m0 m1 M) (A : LinearCode F2 (RQ (chainR d k) d))
    (hZA : ∀ b ∉ chainRnd d k, (rectSched (chainR d k) d).hZ b ∈ A.dual)
    (hzS : ∀ j, 1 ≤ j → j ≤ k →
      zrow (chainR d k) d (sRow d j - 1) + zrow (chainR d k) d (sRow d j + 1) ∈ A.dual)
    (hzP : ∀ j ≤ k, zrow (chainR d k) d (j * (d + 1)) ∈ A.dual)
    {dec : Decoder (dem (circHT (chainSched d k T m0 m1))
      (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
      (faultModelHT (chainSched d k T m0 m1)))} (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2)
      (o₀ : Fin k ⊕ Fin (k + 1) → F2),
      ∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ},
        ψ ∈ (stateHCode (S := rectSched (chainR d k) d) (T := T) A).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
            (rectSched (chainR d k) d).nZ 4 T) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelHT (chainSched d k T m0 m1)) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) w) (liftIdeal (PostSelect.dirac o₀)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ min d M /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  tvMH_decoded_tv_le A cut_isSub (chainE d k T m0 m1) cut_constAt
    (cut_detCond A fun b hb _ => hZA b hb) _ (chainW_detCond hd hM A hzS hzP) card_sX_le
    card_sZ_le (le_min hd hM1) (distGE_chainJoint hd hM) hdec

/-- The dual seam input: the patches in `|+…+⟩`, the seams in `|0⟩`. -/
noncomputable abbrev chainStateH (d k T : ℕ) :
    (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ :=
  cssZeroState (inputHCSS (S := rectSched (chainR d k) d) (T := T) (chainCode d k))

/-- `X`-type lattice surgery on a chain from the dual seam input, decoded by minimum weight. -/
theorem chainX_seam_minWeight_tv_le (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (hM1 : 1 ≤ M) (hM : Windows k T m0 m1 M) :
    ∃ (d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2)
      (o₀ : Fin k ⊕ Fin (k + 1) → F2),
      ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
          (rectSched (chainR d k) d).nZ 4 T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
        statDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
            (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
            (faultModelHT (chainSched d k T m0 m1))
            (dem (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelHT (chainSched d k T m0 m1))).minWeightDecoder d₀
            (Matrix.vecMulVec (chainStateH d k T) (star (chainStateH d k T))) w)
            (liftIdeal (PostSelect.dirac o₀)) ≤
          (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
              (rectSched (chainR d k) d).nZ 4 T) : ℝ) /
              (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
            (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ min d M /
            (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  obtain ⟨d₀, o₀, h⟩ := chainX_decoded_tv_le d k T m0 m1 M hd hM1 hM (chainCode d k)
    chainCode_hZA (chainCode_hzS hd) (chainCode_hzP hd)
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving
  exact ⟨d₀, o₀, fun hw hp hpt =>
    h (cssZeroState_mem_zeroCodeSpace _) (cssZeroState_norm _) hw hp hpt⟩

/-- **The threshold theorem for `X`-type multi-patch lattice surgery.** -/
theorem chainX_threshold (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ (d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2)
        (o₀ : Fin k ⊕ Fin (k + 1) → F2),
        ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
            (rectSched (chainR d k) d).nZ 4 (3 * d)) → ℝ},
          IsLocalStochastic w (fun _ => p) →
          statDist (mixedDecodedOutLaw
              (circHT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
              (detectorsHTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
              (faultModelHT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
              (DistProblem.minWeightDecoder
                (dem (circHT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                  (detectorsHTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                    (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                    (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                  (faultModelHT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))))) d₀
              (Matrix.vecMulVec (chainStateH d k (3 * d)) (star (chainStateH d k (3 * d)))) w)
              (liftIdeal (PostSelect.dirac o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := RotatedMemory.eventually_cubic_bound_le' (K := 420 * ((k : ℝ) + 1))
    (by positivity) hp0 hp hε
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨hd1, hN⟩ := hD d hd
  obtain ⟨d₀, o₀, h⟩ := chainX_seam_minWeight_tv_le d k (3 * d) (fun _ => d) (fun _ => 2 * d)
    (d + 1) hd1 (by omega) (windows_ghz d k)
  refine ⟨d₀, o₀, fun hw => ?_⟩
  have h' := h hw hp0 hp
  rw [show min d (d + 1) = d by omega] at h'
  exact h'.trans (hN _ (card_mech_chain_le d k))

/-- **The threshold theorem for `X`-type multi-patch lattice surgery under circuit-level
depolarizing noise.** -/
theorem chainX_threshold_depol (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ (d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2)
        (o₀ : Fin k ⊕ Fin (k + 1) → F2),
          statDist (mixedDecodedOutLaw
              (circHT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
              (detectorsHTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
              (faultModelHT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
              (DistProblem.minWeightDecoder
                (dem (circHT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                  (detectorsHTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                    (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                    (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                  (faultModelHT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))))) d₀
              (Matrix.vecMulVec (chainStateH d k (3 * d)) (star (chainStateH d k (3 * d))))
              (depolWeight (rectSched (chainR d k) d) (3 * d) p))
              (liftIdeal (PostSelect.dirac o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := chainX_threshold k hp0 hp hε
  exact ⟨D, fun d hd => let ⟨d₀, o₀, h⟩ := hD d hd
    ⟨d₀, o₀, h (isLocalStochastic_depolWeight hp0
      (hp.le.trans RotatedMemory.threshold_le_one))⟩⟩

end TVChain
