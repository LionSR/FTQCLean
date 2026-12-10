/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.ChainConverse
import FTQCLean.FT.CircuitTV.MemoryOptimal

/-!
# Threshold and optimality for chain lattice surgery

Below threshold, the minimum-weight decoded chain surgery of `k + 1` distance-`d` surface-code
patches has decoded error at most `|faults| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`, which decays
exponentially in `d`. Under depolarizing noise no decoder does better than
`C(d, d/2+1) (p/16)^(d/2+1) (1 - p)^L` on the logical `|0⟩` input: the decoded error decays as
`p^Θ(d)` and not faster, whatever the decoder.

## Main results

* `TVExtraction.le_sum_min_depolWeight`: both halves of every split of a weight-`d` logical carry
  depolarizing weight at least `(p/16)^(d/2+1) (1 - p)^L`.
* `TVExtraction.tvR_threshold_optimal`: the cluster bound for minimum-weight decoding and the
  lower bound for every decoder, with one reference syndrome.
* `TVChain.chainR_threshold_optimal_depol`: the instance for chain surgery under depolarizing
  noise.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open MinWeightConverse FTQCLean.Semantics

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]
variable {O : Type} [Fintype O] [DecidableEq O]

/-- **Both halves of a split carry depolarizing weight.** For a set `X` of `d` data qubits, idle
faults on a `(d/2 + 1)`-subset `Y` and on its complement `X \ Y` each have depolarizing weight
at least `(p/16)^(d/2+1) (1 - p)^L`. Summed over the `C(d, d/2+1)` subsets. -/
theorem le_sum_min_depolWeight {X : Finset V} {d : ℕ} (hX : X.card = d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) *
        (1 - p) ^ Fintype.card (Fin (T + 1) × Loc V S.sh)) ≤
      ∑ Y ∈ X.powersetCard (d / 2 + 1),
        min (depolWeight S.sh T p (idleSet S Y)) (depolWeight S.sh T p (idleSet S (X \ Y))) := by
  have hq0 : 0 ≤ p / 16 := by positivity
  have hq1 : p / 16 ≤ 1 := by linarith
  have h1p : 0 ≤ (1 - p) ^ Fintype.card (Fin (T + 1) × Loc V S.sh) := pow_nonneg (by linarith) _
  have hc : ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) *
      (1 - p) ^ Fintype.card (Fin (T + 1) × Loc V S.sh)) =
      ∑ _Y ∈ X.powersetCard (d / 2 + 1), (p / 16) ^ (d / 2 + 1) *
        (1 - p) ^ Fintype.card (Fin (T + 1) × Loc V S.sh) := by
    rw [sum_const, card_powersetCard, hX, nsmul_eq_mul]
  rw [hc]
  refine sum_le_sum fun Y hY => le_min ?_ ?_
  · obtain ⟨_, hYc⟩ := mem_powersetCard.1 hY
    have h := le_depolWeight_idleSet (S := S) hp0 hp1 Y
    rwa [hYc] at h
  · obtain ⟨hYX, hYc⟩ := mem_powersetCard.1 hY
    have h := le_depolWeight_idleSet (S := S) hp0 hp1 (X \ Y)
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 ?_) h1p) h
    rw [card_sdiff_of_subset hYX, hYc, hX]
    omega

/-- **Threshold and optimality.** There is one reference syndrome `d₀` for which both of the
following hold.
* Upper bound for minimum-weight decoding: on every input `ψ` of the code, below threshold, the
  decoded law is the Born law of the observables up to the cluster bound
  `|faults| / (e Δ) · (2 e Δ √p)^N / (1 - 2 e Δ √p)`.
* Lower bound for every decoder: on the logical `|0⟩` input, the decoded law is, away from the
  Born law, at least `∑_Y min (w(idle Y), w(idle (X \ Y)))` over the `k`-subsets of any logical
  `X` with `|X| < 2k`. -/
theorem tvR_threshold_optimal (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (hsub : S.IsSub) (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {N : ℕ} (hN1 : 1 ≤ N) (hd : (memDemTM S E W).DistGE N)
    {dec : Decoder (memDemTM S E W)} (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2,
      (∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := S.sh) (T := T) ⊥ B hB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) ^ N /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (memDemTM S E W)) {X : Finset V}, F2.indicator X ∈ B.dual →
        ∀ {o₁ : O}, dReg (W o₁) 0 ⬝ᵥ F2.indicator X ≠ 0 → ∀ {k : ℕ}, X.card < 2 * k →
        ∀ {w : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ}
          {q : Mech V S.sh.nX S.sh.nZ S.sh.W T → ℝ}, IsLocalStochastic w q →
          ∑ Y ∈ X.powersetCard k, min (w (idleSet S Y)) (w (idleSet S (X \ Y))) ≤
            tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec' d₀
                (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
                  (star (zeroInput (S := S.sh) (T := T) B hB))) w)
              (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (zeroInput (S := S.sh) (T := T) B hB))) := by
  obtain ⟨d₀, hz⟩ := FlatCircuit.cleanDetObsProb_eq_zero_of_isDeterministic (O := O)
    (circT S) measHermitian_circT (detectorsTM S E W) (stateCodeB (S := S.sh) (T := T) ⊥ B hB)
    (detectorsTM_isDeterministic_B ⊥ B hB E W hdet)
    (fun d => isCommutingCheck_of_zSupp (zSupp_detRowE E d))
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_, fun dec' _ hXB _ ho _ hk _ _ hw =>
    tvR_any_ge B hB E hdet W hWz hWX dec' d₀
      (hz (zeroInput_mem (S := S.sh) (T := T) B hB)) hXB ho hk hw⟩
  have hlaw : cleanObsLaw (circT S) (detectorsTM S E W) (vecMulVec ψ (star ψ)) d₀ =
      zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ := by
    funext o
    rw [← sum_cleanDetObsProb_circT ⊥ B hB hψ E W hWz hWX o, cleanObsLaw,
      Finset.sum_eq_single d₀ (fun d _ hd => hz hψ d o hd) (fun h => absurd (mem_univ _) h)]
  rw [← hlaw]
  exact qicCircuit_decoded_tv_le_random_of_ldpc (circT S) (detectorsTM S E W) (faultModelT S)
    hmin.isClusterHalving (degree_memDemTM_le hsub E hconst W hX hZ) (one_le_memDelta _ _ _) hd
    hN1 _ d₀ (hz hψ) (isProbDist_cleanObsLaw (circT S) measHermitian_circT _ hnorm d₀ (hz hψ))
    hw hp0 hp

end TVExtraction

namespace TVChain

/-- **Threshold and optimality for chain lattice surgery.** For the chain surgery of `k + 1`
distance-`d` rotated surface-code patches under location-wise depolarizing noise of strength
`p ∈ [0, 1]`, there is one reference syndrome `d₀` for which:
* the minimum-weight decoder reaches, on every input `ψ` of the patches and below threshold, the
  Born law of `Z_j ⊗ Z_{j+1}` and `Z_j` up to `|faults| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`;
* **no decoder** gets the logical `|0⟩` input closer to its Born law than
  `C(d, d/2+1) (p/16)^(d/2+1) (1 - p)^L`.

Below threshold the decoded error therefore decays as `p^Θ(d)`, and no decoder beats the
exponent `d/2 + 1`. -/
theorem chainR_threshold_optimal_depol (d k : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (3 * d) → F2) → ℂ},
        ψ ∈ (patchCode d k (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (chS d k)) (detectorsTM (chS d k) (chE d k) (chW d k))
              (faultModelT (chS d k)) (memDemTM (chS d k) (chE d k) (chW d k)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d k) d) (3 * d) p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 (3 * d)) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (memDemTM (chS d k) (chE d k) (chW d k)),
        ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) *
            (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
              Loc (RQ (chainR d k) d) (rectSched (chainR d k) d))) ≤
          tvDist (mixedDecodedOutLaw (circT (chS d k)) (detectorsTM (chS d k) (chE d k) (chW d k))
              (faultModelT (chS d k)) dec d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d) (patchZ d k)
                  (patchZ_le_dual_bot d k))
                (star (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d) (patchZ d k)
                  (patchZ_le_dual_bot d k))))
              (depolWeight (rectSched (chainR d k) d) (3 * d) p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d)
                (patchZ d k) (patchZ_le_dual_bot d k)))) := by
  have hw := isLocalStochastic_depolWeight (S := rectSched (chainR d k) d) (T := 3 * d) hp0 hp1
  have hM := windows_ghz d k
  have hW := chainW_detCond hd hM ⊥ (fun _ _ _ => mem_dual_bot_chain _)
    (fun _ _ => mem_dual_bot_chain _)
  have hdist : (memDemTM (chS d k) (chE d k) (chW d k)).DistGE d := by
    have h := distGE_chainJoint hd hM
    rwa [show min d (d + 1) = d by omega] at h
  have e : (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
      (dReg (S := chS d k) (chW d k o) 0)) = fun o => dataZ (chainLog d k o) :=
    funext fun o => by rw [dReg_chainW_zero hd hM]
  obtain ⟨d₀, hup, hlow⟩ := tvR_threshold_optimal (patchZ d k) (patchZ_le_dual_bot d k)
    cut_isSub (chE d k) cut_constAt
    (cut_detCond (patchZ d k).dual fun b hb _ => by
      rw [LinearCode.dual_dual]; exact Submodule.subset_span ⟨b, hb, rfl⟩) _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le hd hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, fun dec => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    rwa [e] at h
  · have ho : dReg (S := chS d k) (chW d k (.inr 0)) 0 ⬝ᵥ F2.indicator (patchCol d k) ≠ 0 := by
      rw [indicator_patchCol, dReg_chainW_zero hd hM]
      simp only [chainLog, Fin.val_zero, zero_mul]
      rw [zrow_dotProduct_xcolLow (by change 0 < k * (d + 1) + d; omega) (by omega) (by omega)]
      exact one_ne_zero
    have h := hlow dec (X := patchCol d k)
      (by rw [indicator_patchCol]; exact xcolLow_mem_dual_patchZ d k) ho
      (k := d / 2 + 1) (by rw [card_patchCol d k hd]; omega) hw
    rw [e] at h
    exact (le_sum_min_depolWeight (S := chS d k) (card_patchCol d k hd) hp0 hp1).trans h

end TVChain
