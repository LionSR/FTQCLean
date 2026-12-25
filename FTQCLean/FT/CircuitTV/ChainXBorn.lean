/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.ChainBorn
import FTQCLean.FT.CircuitTV.BornH

/-!
# `X`-type lattice surgery on a chain measures the logical `X` operators with the Born law

The Hadamard dual of `FT/CircuitTV/ChainBorn.lean`: the `X`-merge of a chain measures the data
operators `X^{chainLog d k o}` (the logical `X_j ⊗ X_{j+1}` of neighbouring patches and the logical
`X_j` of every patch), and below threshold the decoded noisy joint law of the outcomes is their
joint Born law on every input state of the dual patches, up to the cluster bound.

## Main results

* `TVChain.chainXR_born_tv_le`: the decoded law is the Born law up to the cluster bound.
* `TVChain.chainXR_born_threshold`, `TVChain.chainXR_born_threshold_depol`: **the threshold
  theorem for `X`-type multi-patch lattice surgery as a logical measurement**.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut

namespace TVChain

variable {d k T : ℕ} {m0 m1 : ℕ → ℕ}

/-- The dual input code of the patches: the data in any state on which the `X`-checks of the dual
patches are `+1` (every logical state of the patches, any state of the seams). -/
def patchHCode (d k T : ℕ) :
    StabCode (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T) :=
  stateHCodeB (S := rectSched (chainR d k) d) (T := T) ⊥ (patchZ d k) (patchZ_le_dual_bot d k)

/-- **The decoded law of the `X`-type chain surgery is the Born law of `X^{chainLog d k}`** up to
the cluster bound with distance `min(d, M)`, on every input state of `stateHCodeB A B` whose data
`X`-stabilizers `B` contain the duals of the checks off the seams. -/
theorem chainXR_born_tv_le (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d) (hM1 : 1 ≤ M)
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
          tvDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelHT (chainSched d k T m0 m1)) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) w)
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ min d M /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  have hW := chainW_detCond_bot hd hM
  have e := dataZ_dReg_chainW hd hM
  obtain ⟨d₀, h⟩ := tvRH_born_tv_le A B hAB cut_isSub (chainE d k T m0 m1) cut_constAt
    (cut_detCond B.dual fun b hb _ => by rw [LinearCode.dual_dual]; exact hZB b hb) _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le (le_min hd hM1)
    (distGE_chainJoint hd hM) hdec
  refine ⟨d₀, fun {ψ} hψ hnorm {w p} hw hp0 hp => ?_⟩
  have h' := h hψ hnorm hw hp0 hp
  rwa [e] at h'

/-- **The threshold theorem for `X`-type multi-patch lattice surgery as a logical measurement.**
Below threshold, for large distance the simultaneous `X`-merge of a chain outputs, on every input
state of the dual patches, the outcomes of `X_j ⊗ X_{j+1}` and `X_j` with their joint Born law up
to total-variation error `ε`. -/
theorem chainXR_born_threshold (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
        ∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (3 * d) → F2) → ℂ},
          ψ ∈ (patchHCode d k (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
              (rectSched (chainR d k) d).nZ 4 (3 * d)) → ℝ},
            IsLocalStochastic w (fun _ => p) →
            tvDist (mixedDecodedOutLaw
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
              (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d)
                (T := 3 * d) (chainLog d k o)) ψ)) ≤ ε := by
  obtain ⟨D, hD⟩ := RotatedMemory.eventually_cubic_bound_le' (K := 420 * ((k : ℝ) + 1))
    (by positivity) hp0 hp hε
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨hd1, hN⟩ := hD d hd
  obtain ⟨d₀, h⟩ := chainXR_born_tv_le d k (3 * d) (fun _ => d) (fun _ => 2 * d) (d + 1) hd1
    (by omega) (windows_ghz d k) ⊥ (patchZ d k) (patchZ_le_dual_bot d k)
    (fun b hb => Submodule.subset_span ⟨b, hb, rfl⟩)
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving
  refine ⟨d₀, fun {_} hψ hnorm {_} hw => ?_⟩
  have h' := h hψ hnorm hw hp0 hp
  rw [show min d (d + 1) = d by omega] at h'
  exact h'.trans (hN _ (card_mech_chain_le d k))

/-- **The threshold theorem for `X`-type multi-patch lattice surgery as a logical measurement,
under circuit-level depolarizing noise.** -/
theorem chainXR_born_threshold_depol (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
        ∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (3 * d) → F2) → ℂ},
          ψ ∈ (patchHCode d k (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
            tvDist (mixedDecodedOutLaw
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
              (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d)
                (T := 3 * d) (chainLog d k o)) ψ)) ≤ ε := by
  obtain ⟨D, hD⟩ := chainXR_born_threshold k hp0 hp hε
  exact ⟨D, fun d hd => let ⟨d₀, h⟩ := hD d hd
    ⟨d₀, fun hψ hnorm => h hψ hnorm (isLocalStochastic_depolWeight hp0
      (hp.le.trans RotatedMemory.threshold_le_one))⟩⟩

end TVChain
