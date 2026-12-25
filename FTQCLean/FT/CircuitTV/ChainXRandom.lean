/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.ChainRandom
import FTQCLean.FT.CircuitTV.ChainX
import FTQCLean.FT.CircuitTV.RandomH

/-!
# `X`-type lattice surgery on a chain of patches from every logical input

The Hadamard dual of `FT/CircuitTV/ChainRandom.lean`: the input is any state of the data on which
the `X`-checks of the dual patches (the duals of the checks off the seams) are `+1`, in particular
every logical state of the `k + 1` patches, with the seam qubits in any state. The decoded noisy
joint law of the in-flight `X_{j-1} ⊗ X_j` outcomes and the final patch logicals `X_j` is close to
the noiseless one.

## Main results

* `TVChain.chainXR_decoded_tv_le`: the threshold bound on every input of `stateHCodeB A B`.
* `TVChain.chainXR_threshold`, `TVChain.chainXR_threshold_depol`: **the threshold theorems for
  the simultaneous `X`-merge of a chain on every logical input**.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut

namespace TVChain

/-- **The threshold bound for `X`-type lattice surgery on a chain, from every input.** -/
theorem chainXR_decoded_tv_le (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (hM : Windows k T m0 m1 M) (A B : LinearCode F2 (RQ (chainR d k) d)) (hAB : B ≤ A.dual)
    (hZB : ∀ b ∉ chainRnd d k, (rectSched (chainR d k) d).hZ b ∈ B)
    {dec : Decoder (dem (circHT (chainSched d k T m0 m1))
      (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
      (faultModelHT (chainSched d k T m0 m1)))} (hdec : dec.IsClusterHalving) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      ∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ},
        ψ ∈ (stateHCodeB (S := rectSched (chainR d k) d) (T := T) A B hAB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
            (rectSched (chainR d k) d).nZ 4 T) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelHT (chainSched d k T m0 m1)) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) w)
            (liftIdeal (cleanObsLaw (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (Matrix.vecMulVec ψ (star ψ)) d₀)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ min d M /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  tvRH_decoded_tv_le A B hAB cut_isSub (chainE d k T m0 m1) cut_constAt
    (cut_detCond B.dual fun b hb _ => by rw [LinearCode.dual_dual]; exact hZB b hb) _
    card_sX_le card_sZ_le (le_min hd hM1) (distGE_chainJoint hd hM) hdec

/-- The dual input code of the patches: the data in any state on which the `X`-checks of the dual
patches are `+1` (every logical state of the patches, any state of the seams). -/
def patchHCode (d k T : ℕ) :
    StabCode (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T) :=
  stateHCodeB (S := rectSched (chainR d k) d) (T := T) ⊥ (patchZ d k) (patchZ_le_dual_bot d k)

/-- `X`-type lattice surgery on a chain from every input of the dual patch code, decoded by
minimum weight. -/
theorem chainXR_minWeight_tv_le (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (hM1 : 1 ≤ M) (hM : Windows k T m0 m1 M) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      ∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ},
        ψ ∈ (patchHCode d k T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
            (rectSched (chainR d k) d).nZ 4 T) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelHT (chainSched d k T m0 m1))
              (DistProblem.minWeightDecoder (dem (circHT (chainSched d k T m0 m1))
                (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
                  (chainW d k T m0 m1))
                (faultModelHT (chainSched d k T m0 m1)))) d₀
              (Matrix.vecMulVec ψ (star ψ)) w)
            (liftIdeal (cleanObsLaw (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (Matrix.vecMulVec ψ (star ψ)) d₀)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ min d M /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  chainXR_decoded_tv_le d k T m0 m1 M hd hM1 hM ⊥ (patchZ d k) (patchZ_le_dual_bot d k)
    (fun b hb => Submodule.subset_span ⟨b, hb, rfl⟩)
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving

/-- **The threshold theorem for `X`-type multi-patch lattice surgery on every logical input.** -/
theorem chainXR_threshold (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
        ∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (3 * d) → F2) → ℂ},
          ψ ∈ (patchHCode d k (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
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
                (Matrix.vecMulVec ψ (star ψ)) w)
              (liftIdeal (cleanObsLaw
                (circHT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (detectorsHTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (Matrix.vecMulVec ψ (star ψ)) d₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := RotatedMemory.eventually_cubic_bound_le' (K := 420 * ((k : ℝ) + 1))
    (by positivity) hp0 hp hε
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨hd1, hN⟩ := hD d hd
  obtain ⟨d₀, h⟩ := chainXR_minWeight_tv_le d k (3 * d) (fun _ => d) (fun _ => 2 * d)
    (d + 1) hd1 (by omega) (windows_ghz d k)
  refine ⟨d₀, fun {_} hψ hnorm {_} hw => ?_⟩
  have h' := h hψ hnorm hw hp0 hp
  rw [show min d (d + 1) = d by omega] at h'
  exact h'.trans (hN _ (card_mech_chain_le d k))

/-- **The threshold theorem for `X`-type multi-patch lattice surgery on every logical input,
under circuit-level depolarizing noise.** -/
theorem chainXR_threshold_depol (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
        ∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (3 * d) → F2) → ℂ},
          ψ ∈ (patchHCode d k (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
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
                (Matrix.vecMulVec ψ (star ψ))
                (depolWeight (rectSched (chainR d k) d) (3 * d) p))
              (liftIdeal (cleanObsLaw
                (circHT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (detectorsHTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (Matrix.vecMulVec ψ (star ψ)) d₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := chainXR_threshold k hp0 hp hε
  exact ⟨D, fun d hd => let ⟨d₀, h⟩ := hD d hd
    ⟨d₀, fun hψ hnorm => h hψ hnorm (isLocalStochastic_depolWeight hp0
      (hp.le.trans RotatedMemory.threshold_le_one))⟩⟩

end TVChain
