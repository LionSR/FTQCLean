/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Chain
import FTQCLean.FT.CircuitTV.Random

/-!
# Lattice surgery on a chain of patches from every logical input

The threshold theorem for the chain surgery of `FT/CircuitTV/Chain.lean` asks every logical outcome
to be deterministic on the input, which forces a single input state. Here the input is any state
of the data on which the `Z`-checks of the patches (the checks off the seams) are `+1`: in
particular every logical state of the `k + 1` patches, with the seam qubits in any state. The
logical outcomes (the in-flight `Z_{j-1} ⊗ Z_j` outcome of every seam and the final logical `Z` of
every patch) are now random, and the decoded noisy joint law is compared with the noiseless one.

## Main results

* `TVChain.chainR_decoded_tv_le`: **the threshold bound on every input of `stateCodeB A B`** whose
  data `Z`-stabilizers `B` hold the checks off the seams.
* `TVChain.chainR_threshold`: **the threshold theorem for multi-patch lattice surgery on every
  logical input**, uniformly over the inputs, and `TVChain.chainR_threshold_depol` under
  circuit-level depolarizing noise.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut

namespace TVChain

variable {d k T : ℕ} {m0 m1 : ℕ → ℕ}

/-- **The circuit-level threshold bound for lattice surgery on a chain of patches, from every
input.** For every input state of `stateCodeB A B` whose data `Z`-stabilizers `B` contain the
checks off the seams, the decoded noisy joint law of the seam outcomes and the patch logicals is
close to their noiseless joint law, with distance `min(d, M)`. -/
theorem chainR_decoded_tv_le (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (hM : Windows k T m0 m1 M) (A B : LinearCode F2 (RQ (chainR d k) d)) (hAB : B ≤ A.dual)
    (hZB : ∀ b ∉ chainRnd d k, (rectSched (chainR d k) d).hZ b ∈ B)
    {dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
      (chainW d k T m0 m1))} (hdec : dec.IsClusterHalving) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      ∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := rectSched (chainR d k) d) (T := T) A B hAB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
            (rectSched (chainR d k) d).nZ 4 T) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
              (detectorsTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelT (chainSched d k T m0 m1)) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) w)
            (liftIdeal (cleanObsLaw (circT (chainSched d k T m0 m1))
              (detectorsTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (Matrix.vecMulVec ψ (star ψ)) d₀)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ min d M /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  tvR_decoded_tv_le A B hAB cut_isSub (chainE d k T m0 m1) cut_constAt
    (cut_detCond B.dual fun b hb _ => by rw [LinearCode.dual_dual]; exact hZB b hb) _
    card_sX_le card_sZ_le (le_min hd hM1) (distGE_chainJoint hd hM) hdec

/-! ### The patch input -/

/-- The `Z`-stabilizers of the patches: the span of the checks off the seams. -/
def patchZ (d k : ℕ) : LinearCode F2 (RQ (chainR d k) d) :=
  Submodule.span F2 ((fun b => (rectSched (chainR d k) d).hZ b) '' {b | b ∉ chainRnd d k})

theorem patchZ_le_dual_bot (d k : ℕ) : patchZ d k ≤ (⊥ : LinearCode F2 (RQ (chainR d k) d)).dual :=
  fun _ _ => LinearCode.mem_dual.2 fun y hy => by
    rw [Submodule.mem_bot] at hy
    rw [hy, zero_dotProduct]

/-- The input code of the patches: the data in any state on which the `Z`-checks of the patches
are `+1` (every logical state of the patches, any state of the seams), the `X`-check ancillas in
`|+⟩` and the `Z`-check ancillas in `|0⟩`. -/
def patchCode (d k T : ℕ) :
    StabCode (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T) :=
  stateCodeB (S := rectSched (chainR d k) d) (T := T) ⊥ (patchZ d k) (patchZ_le_dual_bot d k)

/-- **The minimum-weight decoder** on every input of the patch code. -/
theorem chainR_minWeight_tv_le (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (hM1 : 1 ≤ M) (hM : Windows k T m0 m1 M) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      ∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ},
        ψ ∈ (patchCode d k T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
            (rectSched (chainR d k) d).nZ 4 T) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
              (detectorsTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelT (chainSched d k T m0 m1))
              (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
                (chainW d k T m0 m1)).minWeightDecoder d₀
              (Matrix.vecMulVec ψ (star ψ)) w)
            (liftIdeal (cleanObsLaw (circT (chainSched d k T m0 m1))
              (detectorsTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (Matrix.vecMulVec ψ (star ψ)) d₀)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ min d M /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  chainR_decoded_tv_le d k T m0 m1 M hd hM1 hM ⊥ (patchZ d k) (patchZ_le_dual_bot d k)
    (fun b hb => Submodule.subset_span ⟨b, hb, rfl⟩)
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving

/-! ### The threshold theorem -/

/-- **The threshold theorem for multi-patch lattice surgery on every logical input.** For every
number `k + 1` of patches, every physical error rate `p` below the threshold `(2 e Δ)⁻²` and every
`ε > 0`, there is a distance beyond which the simultaneous `Z`-merge of a chain of `k + 1`
distance-`d` rotated surface-code patches (`d` rounds on the separate patches, `d + 1` merged
rounds, `d` rounds after the split; decoded by minimum weight) outputs the `k` seam outcomes
`Z_{j-1} ⊗ Z_j` and the `k + 1` final patch logicals with their noiseless joint law up to
total-variation error `ε`, uniformly over all input states of the patches and all local
stochastic circuit noise of strength `p`. -/
theorem chainR_threshold (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
        ∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (3 * d) → F2) → ℂ},
          ψ ∈ (patchCode d k (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
              (rectSched (chainR d k) d).nZ 4 (3 * d)) → ℝ},
            IsLocalStochastic w (fun _ => p) →
            statDist (mixedDecodedOutLaw
                (circT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (detectorsTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (faultModelT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (memDemTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d))).minWeightDecoder d₀
                (Matrix.vecMulVec ψ (star ψ)) w)
              (liftIdeal (cleanObsLaw
                (circT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (detectorsTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (Matrix.vecMulVec ψ (star ψ)) d₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := RotatedMemory.eventually_cubic_bound_le' (K := 420 * ((k : ℝ) + 1))
    (by positivity) hp0 hp hε
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨hd1, hN⟩ := hD d hd
  obtain ⟨d₀, h⟩ := chainR_minWeight_tv_le d k (3 * d) (fun _ => d) (fun _ => 2 * d)
    (d + 1) hd1 (by omega) (windows_ghz d k)
  refine ⟨d₀, fun {_} hψ hnorm {_} hw => ?_⟩
  have h' := h hψ hnorm hw hp0 hp
  rw [show min d (d + 1) = d by omega] at h'
  exact h'.trans (hN _ (card_mech_chain_le d k))

/-- **The threshold theorem for multi-patch lattice surgery on every logical input, under
circuit-level depolarizing noise.** -/
theorem chainR_threshold_depol (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
        ∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (3 * d) → F2) → ℂ},
          ψ ∈ (patchCode d k (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
            statDist (mixedDecodedOutLaw
                (circT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (detectorsTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (faultModelT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (memDemTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d))).minWeightDecoder d₀
                (Matrix.vecMulVec ψ (star ψ))
                (depolWeight (rectSched (chainR d k) d) (3 * d) p))
              (liftIdeal (cleanObsLaw
                (circT (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (detectorsTM (chainSched d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainE d k (3 * d) (fun _ => d) (fun _ => 2 * d))
                  (chainW d k (3 * d) (fun _ => d) (fun _ => 2 * d)))
                (Matrix.vecMulVec ψ (star ψ)) d₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := chainR_threshold k hp0 hp hε
  exact ⟨D, fun d hd => let ⟨d₀, h⟩ := hD d hd
    ⟨d₀, fun hψ hnorm => h hψ hnorm (isLocalStochastic_depolWeight hp0
      (hp.le.trans RotatedMemory.threshold_le_one))⟩⟩

end TVChain
