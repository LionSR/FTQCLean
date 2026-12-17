/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.ChainXTimelike
import FTQCLean.FT.SharpExponent

/-!
# The exact error exponent of lattice surgery

With the sharp cluster bound (`ComposableFT.qicCircuit_decoded_tv_le_random_ceil`) the decoded
error of minimum-weight decoding is `O(p^((m+1)/2))` with `m = min(d, M)` the circuit distance,
for the chain surgery of `k + 1` distance-`d` patches with merge windows of at least `M` rounds.
The lower bounds for every decoder have exponent `d/2 + 1` (spacelike) and `L/2 + 1` (timelike,
window of length `L`). For odd `m` these agree: the decoded error is `Θ(p^((m+1)/2))`, with
constants independent of `p`, for minimum-weight decoding, and no decoder does better.

## Main results

* `TVExtraction.tvR_threshold_depol_logical_ceil`,
  `TVExtraction.tvRH_threshold_depol_logical_ceil`: the sharp cluster bound and the logical lower
  bound, with one reference syndrome.
* `TVChain.chain_window_sharp`, `TVChain.chainX_window_sharp`: the sharp cluster bound and the
  timelike and spacelike lower bounds for chain surgery with arbitrary merge windows.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open MinWeightConverse FTQCLean.Semantics

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]
variable {O : Type} [Fintype O] [DecidableEq O]

/-- **The sharp cluster bound and a lower bound for every decoder.** There is one
reference syndrome `d₀` for which both of the following hold.
* Upper bound for minimum-weight decoding: on every input `ψ` of the code, below threshold, the
  decoded law is the Born law of the observables up to the cluster bound
  `|faults| / (e Δ) · (2 e Δ)^N p^((N+1)/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`.
* Lower bound for every decoder: on the logical `|0⟩` input under depolarizing noise of strength
  `p ∈ [0, 1]`, the decoded law is at least `C(|G|, k) (p/16)^k (1 - p)^k` away from the Born
  law, for every nontrivial logical `G` with its mechanisms at distinct locations and every `k`
  with `|G| < 2k ≤ 2|G|`. -/
theorem tvR_threshold_depol_logical_ceil (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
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
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ N * p ^ ((N + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (memDemTM S E W)) {G : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T)},
        Set.InjOn (mechLoc (S := S.sh) (T := T)) (G : Set (Mech V S.sh.nX S.sh.nZ S.sh.W T)) →
        (memDemTM S E W).IsLogical (F2.indicator G) → ∀ {k : ℕ}, G.card < 2 * k →
        k ≤ G.card → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (G.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) ≤
            tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec' d₀
                (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
                  (star (zeroInput (S := S.sh) (T := T) B hB))) (depolWeight S.sh T p))
              (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (zeroInput (S := S.sh) (T := T) B hB))) := by
  obtain ⟨d₀, hz⟩ := FlatCircuit.cleanDetObsProb_eq_zero_of_isDeterministic (O := O)
    (circT S) measHermitian_circT (detectorsTM S E W) (stateCodeB (S := S.sh) (T := T) ⊥ B hB)
    (detectorsTM_isDeterministic_B ⊥ B hB E W hdet)
    (fun d => isCommutingCheck_of_zSupp (zSupp_detRowE E d))
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_, fun dec' _ hG hlog _ hk hkG _ hp0' hp1' =>
    tvR_depol_logical_ge B hB E W hWz hWX dec' d₀
      (hz (zeroInput_mem (S := S.sh) (T := T) B hB)) hG hlog hk hkG hp0' hp1'⟩
  have hlaw : cleanObsLaw (circT S) (detectorsTM S E W) (vecMulVec ψ (star ψ)) d₀ =
      zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ := by
    funext o
    rw [← sum_cleanDetObsProb_circT ⊥ B hB hψ E W hWz hWX o, cleanObsLaw,
      Finset.sum_eq_single d₀ (fun d _ hd => hz hψ d o hd) (fun h => absurd (mem_univ _) h)]
  rw [← hlaw]
  exact qicCircuit_decoded_tv_le_random_ceil (circT S) (detectorsTM S E W) (faultModelT S)
    hmin.isClusterHalving (degree_memDemTM_le hsub E hconst W hX hZ) (one_le_memDelta _ _ _) hd
    hN1 _ d₀ (hz hψ) (isProbDist_cleanObsLaw (circT S) measHermitian_circT _ hnorm d₀ (hz hψ))
    hw hp0 hp

/-- **The sharp cluster bound and a lower bound for every decoder.** There is one
reference syndrome `d₀` for which both of the following hold.
* Upper bound for minimum-weight decoding: on every input `ψ` of the code, below threshold, the
  decoded law is the Born law of the observables up to the cluster bound
  `|faults| / (e Δ) · (2 e Δ)^N p^((N+1)/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`.
* Lower bound for every decoder: on the logical `|+⟩` input under depolarizing noise of strength
  `p ∈ [0, 1]`, the decoded law is at least `C(|G|, k) (p/16)^k (1 - p)^k` away from the Born
  law, for every nontrivial logical `G` with its mechanisms at distinct locations and every `k`
  with `|G| < 2k ≤ 2|G|`. -/
theorem tvRH_threshold_depol_logical_ceil (B : LinearCode F2 V)
    (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (hsub : S.IsSub) (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {N : ℕ} (hN1 : 1 ≤ N) (hd : (memDemTM S E W).DistGE N)
    {dec : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S))}
    (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2,
      (∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateHCodeB (S := S.sh) (T := T) ⊥ B hB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ N * p ^ ((N + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S)))
        {G : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T)},
        Set.InjOn (mechLoc (S := S.sh) (T := T)) (G : Set (Mech V S.sh.nX S.sh.nZ S.sh.W T)) →
        (memDemTM S E W).IsLogical (F2.indicator G) → ∀ {k : ℕ}, G.card < 2 * k →
        k ≤ G.card → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (G.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) ≤
            tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec' d₀
                (vecMulVec (plusInput S.sh T)
                  (star (plusInput S.sh T))) (depolWeight S.sh T p))
              (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (plusInput S.sh T))) := by
  have hdem := dem_circHT (S := S) E W
  obtain ⟨d₀, hz⟩ := FlatCircuit.cleanDetObsProb_eq_zero_of_isDeterministic (O := O)
    (circHT S) measHermitian_circHT (detectorsHTM S E W)
    (stateHCodeB (S := S.sh) (T := T) ⊥ B hB)
    (fun k => (deterministicCheck_hc _ isZInstr_circT (mem_stateHCodeB_hat ⊥ B hB) _).2
      (detectorsTM_isDeterministic_B ⊥ B hB E W hdet k))
    (fun k => (isCommutingCheck_hc _ isZInstr_circT _).2
      (isCommutingCheck_of_zSupp (zSupp_detRowE E k)))
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_, fun dec' _ hG hlog _ hk hkG _ hp0' hp1' =>
    tvRH_depol_logical_ge B hB E W hWz hWX dec' d₀
      (hz (plusInput_mem (S := S.sh) (T := T) B hB)) hG hlog hk hkG hp0' hp1'⟩
  have hlaw : cleanObsLaw (circHT S) (detectorsHTM S E W) (vecMulVec ψ (star ψ)) d₀ =
      xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ := by
    funext o
    rw [← sum_cleanDetObsProb_circHT ⊥ B hB hψ E W hWz hWX o, cleanObsLaw,
      Finset.sum_eq_single d₀ (fun d _ hd => hz hψ d o hd) (fun h => absurd (mem_univ _) h)]
  rw [← hlaw]
  refine qicCircuit_decoded_tv_le_random_ceil (circHT S) (detectorsHTM S E W)
    (faultModelHT S) hmin.isClusterHalving ?_ (one_le_memDelta _ _ _) ?_ hN1 _ d₀
    (hz hψ) (isProbDist_cleanObsLaw (circHT S) measHermitian_circHT _ hnorm d₀ (hz hψ)) hw hp0 hp
  · rw [hdem]; exact degree_memDemTM_le hsub E hconst W hX hZ
  · rw [hdem]; exact hd

end TVExtraction

namespace TVChain

/-- **Lattice surgery with merge windows, with the sharp exponent.** For the chain surgery of
`k + 1` distance-`d` rotated surface-code patches with merge windows of at least `M ≥ 1` rounds,
under location-wise depolarizing noise of strength `p ∈ [0, 1]`, let seam `j` be merged in the
rounds `m0, …, m1` with `1 ≤ m0` and `m1 < T`, and let `L = m1 + 1 - m0`. There is one reference
syndrome `d₀` for which:
* the minimum-weight decoder reaches, on every input `ψ` of the patches and below threshold, the
  Born law of the seam and patch observables up to
  `|faults| / (e Δ) · (2 e Δ)^m p^((m+1)/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)` with
  `m = min(d, M)`;
* **no decoder** gets the logical `|0⟩` input closer to its Born law than
  `C(L, L/2+1) (p/16)^(L/2+1) (1 - p)^(L/2+1)` (timelike: the readout errors of the seam check of
  seam `j` in its window form an undetectable logical error of the seam outcome), nor than
  `C(d, d/2+1) (p/16)^(d/2+1) (1 - p)^(d/2+1)` (spacelike: idle `X` errors on the first column).

When `m` is odd and the window of seam `j` has length `L = m`, or `m = d`, the two exponents
agree. -/
theorem chain_window_sharp (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (hM : Windows k T m0 m1 M) (hM1 : 1 ≤ M) (j : Fin k) (hj0 : 1 ≤ m0 (j.val + 1))
    (hj1 : m1 (j.val + 1) < T) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ},
        ψ ∈ (patchCode d k T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
              (detectorsTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelT (chainSched d k T m0 m1))
              (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
                (chainW d k T m0 m1)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ min d M * p ^ ((min d M + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      (∀ dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
          (chainW d k T m0 m1)),
        (((m1 (j.val + 1) + 1 - m0 (j.val + 1)).choose
            ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1) : ℕ) : ℝ) *
          ((p / 16) ^ ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1) *
            (1 - p) ^ ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1)) ≤
          tvDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
              (detectorsTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelT (chainSched d k T m0 m1)) dec d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d k) d) (T := T) (patchZ d k)
                  (patchZ_le_dual_bot d k))
                (star (zeroInput (S := rectSched (chainR d k) d) (T := T) (patchZ d k)
                  (patchZ_le_dual_bot d k))))
              (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) (zeroInput (S := rectSched (chainR d k) d) (T := T)
                (patchZ d k) (patchZ_le_dual_bot d k))))) ∧
      ∀ dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
          (chainW d k T m0 m1)),
        ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) * (1 - p) ^ (d / 2 + 1)) ≤
          tvDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
              (detectorsTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelT (chainSched d k T m0 m1)) dec d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d k) d) (T := T) (patchZ d k)
                  (patchZ_le_dual_bot d k))
                (star (zeroInput (S := rectSched (chainR d k) d) (T := T) (patchZ d k)
                  (patchZ_le_dual_bot d k))))
              (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) (zeroInput (S := rectSched (chainR d k) d) (T := T)
                (patchZ d k) (patchZ_le_dual_bot d k)))) := by
  have hw := isLocalStochastic_depolWeight (S := rectSched (chainR d k) d) (T := T) hp0 hp1
  have hW := chainW_detCond hd hM ⊥ (fun _ _ _ => mem_dual_bot_chain _)
    (fun _ _ => mem_dual_bot_chain _)
  have hdist := distGE_chainJoint hd hM
  have e : (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
      (dReg (S := chainSched d k T m0 m1) (chainW d k T m0 m1 o) 0)) =
      fun o => dataZ (chainLog d k o) :=
    funext fun o => by rw [dReg_chainW_zero hd hM]
  have hdet : ∀ c ∉ chainE d k T m0 m1, DetCond (S := chainSched d k T m0 m1)
      (patchZ d k).dual (detRow c) :=
    cut_detCond (patchZ d k).dual fun b hb _ => by
      rw [LinearCode.dual_dual]; exact Submodule.subset_span ⟨b, hb, rfl⟩
  obtain ⟨d₀, hup, hlow⟩ := tvR_threshold_depol_logical_ceil (patchZ d k) (patchZ_le_dual_bot d k)
    cut_isSub (chainE d k T m0 m1) cut_constAt hdet _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le (le_min hd hM1) hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, fun dec => ?_, fun dec => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    rwa [e] at h
  · have hwin := hM (j.val + 1) (by omega) (by omega)
    set b := seamCheck d k (j.val + 1) (by omega) with hbdef
    have hzo := zOff_seamCheck (k := k) (m0 := m0) (m1 := m1) hd (j := j.val + 1) (by omega)
      (by omega)
    have hE0 : ∀ t : Fin (T + 2), t.val = m0 (j.val + 1) → (t, b) ∈ chainE d k T m0 m1 := by
      intro t ht
      simp only [chainE, chgE, mem_filter, mem_univ, true_and]
      refine Or.inr ⟨by omega, by omega, ?_⟩
      rw [hzo, hzo, ht, decide_eq_true (by omega : m0 (j.val + 1) ≤ m0 (j.val + 1) ∧
          m0 (j.val + 1) ≤ m1 (j.val + 1)),
        decide_eq_false (by omega : ¬ (m0 (j.val + 1) ≤ m0 (j.val + 1) - 1 ∧
          m0 (j.val + 1) - 1 ≤ m1 (j.val + 1)))]
      decide
    have hE1 : ∀ t : Fin (T + 2), t.val = m1 (j.val + 1) + 1 →
        (t, b) ∈ chainE d k T m0 m1 := by
      intro t ht
      simp only [chainE, chgE, mem_filter, mem_univ, true_and]
      refine Or.inr ⟨by omega, by omega, ?_⟩
      rw [hzo, hzo, ht, Nat.add_sub_cancel,
        decide_eq_false (by omega : ¬ (m0 (j.val + 1) ≤ m1 (j.val + 1) + 1 ∧
          m1 (j.val + 1) + 1 ≤ m1 (j.val + 1))),
        decide_eq_true (by omega : m0 (j.val + 1) ≤ m1 (j.val + 1) ∧
          m1 (j.val + 1) ≤ m1 (j.val + 1))]
      decide
    have ho : ∑ r ∈ window T (m0 (j.val + 1)) (m1 (j.val + 1)),
        chainW d k T m0 m1 (.inl j) (mIdx (Sum.inl (r, b))) ≠ 0 := by
      have hbB : b ∈ seamBand d k (j.val + 1) :=
        seamCheck_mem_seamBand (k := k) hd (j := j.val + 1) (by omega) (by omega)
      rw [chainW_inl hM, sum_congr rfl fun r _ =>
        rMask_apply_inl (S := chainSched d k T m0 m1) _ _ r b]
      simp only [hbB, and_true]
      rw [sum_ite_eq']
      simp only [window, mem_filter, mem_univ, le_refl, hwin.1, and_self, ↓reduceIte]
      exact one_ne_zero
    have hlog := isLogical_roZSet (S := chainSched d k T m0 m1) (chainE d k T m0 m1)
      (chainW d k T m0 m1)
      (fun o => (hW o).1) b hwin.1 hj1 hE0 hE1 ho
    have hcard : (roZSet (chainSched d k T m0 m1) b
        (window T (m0 (j.val + 1)) (m1 (j.val + 1)))).card =
        m1 (j.val + 1) + 1 - m0 (j.val + 1) := by
      rw [card_roZSet, card_window hj1.le]
    have h := hlow dec (mechLoc_injOn_roZSet (S := chainSched d k T m0 m1) b _) hlog
      (k := (m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1) (by rw [hcard]; omega)
      (by rw [hcard]; omega) hp0 hp1
    rw [e, hcard] at h
    exact h
  · have ho : dReg (S := chainSched d k T m0 m1) (chainW d k T m0 m1 (.inr 0)) 0 ⬝ᵥ
        F2.indicator (patchCol d k) ≠ 0 := by
      rw [indicator_patchCol, dReg_chainW_zero hd hM]
      simp only [chainLog, Fin.val_zero, zero_mul]
      rw [zrow_dotProduct_xcolLow (by change 0 < k * (d + 1) + d; omega) (by omega) (by omega)]
      exact one_ne_zero
    have hlog := isLogical_idleSet (S := chainSched d k T m0 m1) (patchZ d k)
      (chainE d k T m0 m1) hdet (chainW d k T m0 m1) (fun o => (hW o).1)
      (by rw [indicator_patchCol]; exact xcolLow_mem_dual_patchZ d k) ho
    have hcard : (idleSet (chainSched d k T m0 m1) (patchCol d k)).card = d := by
      rw [card_idleSet, card_patchCol d k hd]
    have h := hlow dec (mechLoc_injOn_idleSet (S := chainSched d k T m0 m1) _) hlog
      (k := d / 2 + 1) (by rw [hcard]; omega) (by rw [hcard]; omega) hp0 hp1
    rw [e, hcard] at h
    exact h

/-- **`X`-type lattice surgery with merge windows, with the sharp exponent.** For the `X`-type chain
surgery of `k + 1` distance-`d` rotated surface-code patches with merge windows of at least
`M ≥ 1` rounds, under location-wise depolarizing noise of strength `p ∈ [0, 1]`, let seam `j` be
merged in the rounds `m0, …, m1` with `1 ≤ m0` and `m1 < T`, and let `L = m1 + 1 - m0`. There is
one reference syndrome `d₀` for which:
* the minimum-weight decoder reaches, on every input `ψ` of the patches and below threshold, the
  Born law of the seam and patch observables up to
  `|faults| / (e Δ) · (2 e Δ)^m p^((m+1)/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)` with
  `m = min(d, M)`;
* **no decoder** gets the logical `|+⟩` input closer to its Born law than
  `C(L, L/2+1) (p/16)^(L/2+1) (1 - p)^(L/2+1)` (timelike: the readout errors of the seam check of
  seam `j` in its window form an undetectable logical error of the seam outcome), nor than
  `C(d, d/2+1) (p/16)^(d/2+1) (1 - p)^(d/2+1)` (spacelike: idle `Z` errors on the first column).

When `m` is odd and the window of seam `j` has length `L = m`, or `m = d`, the two exponents
agree. -/
theorem chainX_window_sharp (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (hM : Windows k T m0 m1 M) (hM1 : 1 ≤ M) (j : Fin k) (hj0 : 1 ≤ m0 (j.val + 1))
    (hj1 : m1 (j.val + 1) < T) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ},
        ψ ∈ (patchHCode d k T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelHT (chainSched d k T m0 m1))
              (dem (circHT (chainSched d k T m0 m1))
                (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
                (faultModelHT (chainSched d k T m0 m1))).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ min d M * p ^ ((min d M + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      (∀ dec : Decoder (dem (circHT (chainSched d k T m0 m1))
          (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
          (faultModelHT (chainSched d k T m0 m1))),
        (((m1 (j.val + 1) + 1 - m0 (j.val + 1)).choose
            ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1) : ℕ) : ℝ) *
          ((p / 16) ^ ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1) *
            (1 - p) ^ ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1)) ≤
          tvDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelHT (chainSched d k T m0 m1)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d k) d) T)
                (star (plusInput (rectSched (chainR d k) d) T)))
              (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) (plusInput (rectSched (chainR d k) d) T)))) ∧
      ∀ dec : Decoder (dem (circHT (chainSched d k T m0 m1))
          (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
          (faultModelHT (chainSched d k T m0 m1))),
        ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) * (1 - p) ^ (d / 2 + 1)) ≤
          tvDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelHT (chainSched d k T m0 m1)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d k) d) T)
                (star (plusInput (rectSched (chainR d k) d) T)))
              (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) (plusInput (rectSched (chainR d k) d) T))) := by
  have hw := isLocalStochastic_depolWeight (S := rectSched (chainR d k) d) (T := T) hp0 hp1
  have hW := chainW_detCond hd hM ⊥ (fun _ _ _ => mem_dual_bot_chain _)
    (fun _ _ => mem_dual_bot_chain _)
  have hdist := distGE_chainJoint hd hM
  have e : (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
      (dReg (S := chainSched d k T m0 m1) (chainW d k T m0 m1 o) 0)) =
      fun o => dataZ (chainLog d k o) :=
    funext fun o => by rw [dReg_chainW_zero hd hM]
  have hdet : ∀ c ∉ chainE d k T m0 m1, DetCond (S := chainSched d k T m0 m1)
      (patchZ d k).dual (detRow c) :=
    cut_detCond (patchZ d k).dual fun b hb _ => by
      rw [LinearCode.dual_dual]; exact Submodule.subset_span ⟨b, hb, rfl⟩
  obtain ⟨d₀, hup, hlow⟩ := tvRH_threshold_depol_logical_ceil (patchZ d k) (patchZ_le_dual_bot d k)
    cut_isSub (chainE d k T m0 m1) cut_constAt hdet _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le (le_min hd hM1) hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, fun dec => ?_, fun dec => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    rwa [e] at h
  · have hwin := hM (j.val + 1) (by omega) (by omega)
    set b := seamCheck d k (j.val + 1) (by omega) with hbdef
    have hzo := zOff_seamCheck (k := k) (m0 := m0) (m1 := m1) hd (j := j.val + 1) (by omega)
      (by omega)
    have hE0 : ∀ t : Fin (T + 2), t.val = m0 (j.val + 1) → (t, b) ∈ chainE d k T m0 m1 := by
      intro t ht
      simp only [chainE, chgE, mem_filter, mem_univ, true_and]
      refine Or.inr ⟨by omega, by omega, ?_⟩
      rw [hzo, hzo, ht, decide_eq_true (by omega : m0 (j.val + 1) ≤ m0 (j.val + 1) ∧
          m0 (j.val + 1) ≤ m1 (j.val + 1)),
        decide_eq_false (by omega : ¬ (m0 (j.val + 1) ≤ m0 (j.val + 1) - 1 ∧
          m0 (j.val + 1) - 1 ≤ m1 (j.val + 1)))]
      decide
    have hE1 : ∀ t : Fin (T + 2), t.val = m1 (j.val + 1) + 1 →
        (t, b) ∈ chainE d k T m0 m1 := by
      intro t ht
      simp only [chainE, chgE, mem_filter, mem_univ, true_and]
      refine Or.inr ⟨by omega, by omega, ?_⟩
      rw [hzo, hzo, ht, Nat.add_sub_cancel,
        decide_eq_false (by omega : ¬ (m0 (j.val + 1) ≤ m1 (j.val + 1) + 1 ∧
          m1 (j.val + 1) + 1 ≤ m1 (j.val + 1))),
        decide_eq_true (by omega : m0 (j.val + 1) ≤ m1 (j.val + 1) ∧
          m1 (j.val + 1) ≤ m1 (j.val + 1))]
      decide
    have ho : ∑ r ∈ window T (m0 (j.val + 1)) (m1 (j.val + 1)),
        chainW d k T m0 m1 (.inl j) (mIdx (Sum.inl (r, b))) ≠ 0 := by
      have hbB : b ∈ seamBand d k (j.val + 1) :=
        seamCheck_mem_seamBand (k := k) hd (j := j.val + 1) (by omega) (by omega)
      rw [chainW_inl hM, sum_congr rfl fun r _ =>
        rMask_apply_inl (S := chainSched d k T m0 m1) _ _ r b]
      simp only [hbB, and_true]
      rw [sum_ite_eq']
      simp only [window, mem_filter, mem_univ, le_refl, hwin.1, and_self, ↓reduceIte]
      exact one_ne_zero
    have hlog := isLogical_roZSet (S := chainSched d k T m0 m1) (chainE d k T m0 m1)
      (chainW d k T m0 m1)
      (fun o => (hW o).1) b hwin.1 hj1 hE0 hE1 ho
    have hcard : (roZSet (chainSched d k T m0 m1) b
        (window T (m0 (j.val + 1)) (m1 (j.val + 1)))).card =
        m1 (j.val + 1) + 1 - m0 (j.val + 1) := by
      rw [card_roZSet, card_window hj1.le]
    have h := hlow dec (mechLoc_injOn_roZSet (S := chainSched d k T m0 m1) b _) hlog
      (k := (m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1) (by rw [hcard]; omega)
      (by rw [hcard]; omega) hp0 hp1
    rw [e, hcard] at h
    exact h
  · have ho : dReg (S := chainSched d k T m0 m1) (chainW d k T m0 m1 (.inr 0)) 0 ⬝ᵥ
        F2.indicator (patchCol d k) ≠ 0 := by
      rw [indicator_patchCol, dReg_chainW_zero hd hM]
      simp only [chainLog, Fin.val_zero, zero_mul]
      rw [zrow_dotProduct_xcolLow (by change 0 < k * (d + 1) + d; omega) (by omega) (by omega)]
      exact one_ne_zero
    have hlog := isLogical_idleSet (S := chainSched d k T m0 m1) (patchZ d k)
      (chainE d k T m0 m1) hdet (chainW d k T m0 m1) (fun o => (hW o).1)
      (by rw [indicator_patchCol]; exact xcolLow_mem_dual_patchZ d k) ho
    have hcard : (idleSet (chainSched d k T m0 m1) (patchCol d k)).card = d := by
      rw [card_idleSet, card_patchCol d k hd]
    have h := hlow dec (mechLoc_injOn_idleSet (S := chainSched d k T m0 m1) _) hlog
      (k := d / 2 + 1) (by rw [hcard]; omega) (by rw [hcard]; omega) hp0 hp1
    rw [e, hcard] at h
    exact h

/-- **The sharp spacelike sandwich for chain surgery with arbitrary merge windows.** For the chain
surgery of `k + 1` distance-`d` rotated surface-code patches with merge windows of at least `M ≥ 1`
rounds, under location-wise depolarizing noise of strength `p ∈ [0, 1]`, there is one reference
syndrome `d₀` for which the minimum-weight decoder reaches the sharp cluster bound
`|faults| / (e Δ) · (2 e Δ)^m p^((m+1)/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`, `m = min(d, M)`, below
threshold, and no decoder gets the logical `|0⟩` input closer to its Born law than
`C(d, d/2+1) (p/16)^(d/2+1) (1 - p)^(d/2+1)`. -/
theorem chain_window_spacelike_sharp (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (hM : Windows k T m0 m1 M) (hM1 : 1 ≤ M) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ},
        ψ ∈ (patchCode d k T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
              (detectorsTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelT (chainSched d k T m0 m1))
              (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
                (chainW d k T m0 m1)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ min d M * p ^ ((min d M + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
          (chainW d k T m0 m1)),
        ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) * (1 - p) ^ (d / 2 + 1)) ≤
          tvDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
              (detectorsTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelT (chainSched d k T m0 m1)) dec d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d k) d) (T := T) (patchZ d k)
                  (patchZ_le_dual_bot d k))
                (star (zeroInput (S := rectSched (chainR d k) d) (T := T) (patchZ d k)
                  (patchZ_le_dual_bot d k))))
              (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) (zeroInput (S := rectSched (chainR d k) d) (T := T)
                (patchZ d k) (patchZ_le_dual_bot d k)))) := by
  have hw := isLocalStochastic_depolWeight (S := rectSched (chainR d k) d) (T := T) hp0 hp1
  have hW := chainW_detCond hd hM ⊥ (fun _ _ _ => mem_dual_bot_chain _)
    (fun _ _ => mem_dual_bot_chain _)
  have hdist := distGE_chainJoint hd hM
  have e : (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
      (dReg (S := chainSched d k T m0 m1) (chainW d k T m0 m1 o) 0)) =
      fun o => dataZ (chainLog d k o) :=
    funext fun o => by rw [dReg_chainW_zero hd hM]
  have hdet : ∀ c ∉ chainE d k T m0 m1, DetCond (S := chainSched d k T m0 m1)
      (patchZ d k).dual (detRow c) :=
    cut_detCond (patchZ d k).dual fun b hb _ => by
      rw [LinearCode.dual_dual]; exact Submodule.subset_span ⟨b, hb, rfl⟩
  obtain ⟨d₀, hup, hlow⟩ := tvR_threshold_depol_logical_ceil (patchZ d k) (patchZ_le_dual_bot d k)
    cut_isSub (chainE d k T m0 m1) cut_constAt hdet _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le (le_min hd hM1) hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, fun dec => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    rwa [e] at h
  · have ho : dReg (S := chainSched d k T m0 m1) (chainW d k T m0 m1 (.inr 0)) 0 ⬝ᵥ
        F2.indicator (patchCol d k) ≠ 0 := by
      rw [indicator_patchCol, dReg_chainW_zero hd hM]
      simp only [chainLog, Fin.val_zero, zero_mul]
      rw [zrow_dotProduct_xcolLow (by change 0 < k * (d + 1) + d; omega) (by omega) (by omega)]
      exact one_ne_zero
    have hlog := isLogical_idleSet (S := chainSched d k T m0 m1) (patchZ d k)
      (chainE d k T m0 m1) hdet (chainW d k T m0 m1) (fun o => (hW o).1)
      (by rw [indicator_patchCol]; exact xcolLow_mem_dual_patchZ d k) ho
    have hcard : (idleSet (chainSched d k T m0 m1) (patchCol d k)).card = d := by
      rw [card_idleSet, card_patchCol d k hd]
    have h := hlow dec (mechLoc_injOn_idleSet (S := chainSched d k T m0 m1) _) hlog
      (k := d / 2 + 1) (by rw [hcard]; omega) (by rw [hcard]; omega) hp0 hp1
    rw [e, hcard] at h
    exact h

/-- **The sharp spacelike sandwich for `X`-type chain surgery with arbitrary merge windows.** For
the `X`-type chain surgery of `k + 1` distance-`d` rotated surface-code patches with merge windows
of at least `M ≥ 1` rounds, under location-wise depolarizing noise of strength `p ∈ [0, 1]`, there
is one reference syndrome `d₀` for which the minimum-weight decoder reaches the sharp cluster bound
`|faults| / (e Δ) · (2 e Δ)^m p^((m+1)/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`, `m = min(d, M)`, below
threshold, and no decoder gets the logical `|+⟩` input closer to its Born law than
`C(d, d/2+1) (p/16)^(d/2+1) (1 - p)^(d/2+1)`. -/
theorem chainX_window_spacelike_sharp (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (hM : Windows k T m0 m1 M) (hM1 : 1 ≤ M) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ},
        ψ ∈ (patchHCode d k T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelHT (chainSched d k T m0 m1))
              (dem (circHT (chainSched d k T m0 m1))
                (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
                (faultModelHT (chainSched d k T m0 m1))).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ min d M * p ^ ((min d M + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (dem (circHT (chainSched d k T m0 m1))
          (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
          (faultModelHT (chainSched d k T m0 m1))),
        ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) * (1 - p) ^ (d / 2 + 1)) ≤
          tvDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelHT (chainSched d k T m0 m1)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d k) d) T)
                (star (plusInput (rectSched (chainR d k) d) T)))
              (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) (plusInput (rectSched (chainR d k) d) T))) := by
  have hw := isLocalStochastic_depolWeight (S := rectSched (chainR d k) d) (T := T) hp0 hp1
  have hW := chainW_detCond hd hM ⊥ (fun _ _ _ => mem_dual_bot_chain _)
    (fun _ _ => mem_dual_bot_chain _)
  have hdist := distGE_chainJoint hd hM
  have e : (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
      (dReg (S := chainSched d k T m0 m1) (chainW d k T m0 m1 o) 0)) =
      fun o => dataZ (chainLog d k o) :=
    funext fun o => by rw [dReg_chainW_zero hd hM]
  have hdet : ∀ c ∉ chainE d k T m0 m1, DetCond (S := chainSched d k T m0 m1)
      (patchZ d k).dual (detRow c) :=
    cut_detCond (patchZ d k).dual fun b hb _ => by
      rw [LinearCode.dual_dual]; exact Submodule.subset_span ⟨b, hb, rfl⟩
  obtain ⟨d₀, hup, hlow⟩ := tvRH_threshold_depol_logical_ceil (patchZ d k) (patchZ_le_dual_bot d k)
    cut_isSub (chainE d k T m0 m1) cut_constAt hdet _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le (le_min hd hM1) hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, fun dec => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    rwa [e] at h
  · have ho : dReg (S := chainSched d k T m0 m1) (chainW d k T m0 m1 (.inr 0)) 0 ⬝ᵥ
        F2.indicator (patchCol d k) ≠ 0 := by
      rw [indicator_patchCol, dReg_chainW_zero hd hM]
      simp only [chainLog, Fin.val_zero, zero_mul]
      rw [zrow_dotProduct_xcolLow (by change 0 < k * (d + 1) + d; omega) (by omega) (by omega)]
      exact one_ne_zero
    have hlog := isLogical_idleSet (S := chainSched d k T m0 m1) (patchZ d k)
      (chainE d k T m0 m1) hdet (chainW d k T m0 m1) (fun o => (hW o).1)
      (by rw [indicator_patchCol]; exact xcolLow_mem_dual_patchZ d k) ho
    have hcard : (idleSet (chainSched d k T m0 m1) (patchCol d k)).card = d := by
      rw [card_idleSet, card_patchCol d k hd]
    have h := hlow dec (mechLoc_injOn_idleSet (S := chainSched d k T m0 m1) _) hlog
      (k := d / 2 + 1) (by rw [hcard]; omega) (by rw [hcard]; omega) hp0 hp1
    rw [e, hcard] at h
    exact h

/-- **The exact spacelike exponent of chain surgery.** For the chain surgery of `k + 1` distance-`d`
rotated surface-code patches, `d` odd, with merge windows of at least `M ≥ d` rounds, under
location-wise depolarizing noise of strength `p ∈ [0, 1]`, there is one reference syndrome `d₀` for
which the minimum-weight decoder reaches, on every input of the patches and below threshold, the
Born law up to `|faults| / (e Δ) · (2 e Δ)^d p^((d+1)/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`, and **no
decoder** gets the logical `|0⟩` input closer to its Born law than
`C(d, (d+1)/2) (p/16)^((d+1)/2) (1 - p)^((d+1)/2)`. Both are `Θ(p^((d+1)/2))`. -/
theorem chain_exact_exponent (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (hodd : d % 2 = 1) (hM : Windows k T m0 m1 M) (hdM : d ≤ M) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ},
        ψ ∈ (patchCode d k T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
              (detectorsTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelT (chainSched d k T m0 m1))
              (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
                (chainW d k T m0 m1)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ ((d + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
          (chainW d k T m0 m1)),
        ((d.choose ((d + 1) / 2) : ℕ) : ℝ) * ((p / 16) ^ ((d + 1) / 2) * (1 - p) ^ ((d + 1) / 2)) ≤
          tvDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
              (detectorsTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelT (chainSched d k T m0 m1)) dec d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d k) d) (T := T) (patchZ d k)
                  (patchZ_le_dual_bot d k))
                (star (zeroInput (S := rectSched (chainR d k) d) (T := T) (patchZ d k)
                  (patchZ_le_dual_bot d k))))
              (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) (zeroInput (S := rectSched (chainR d k) d) (T := T)
                (patchZ d k) (patchZ_le_dual_bot d k)))) := by
  obtain ⟨d₀, h1, h3⟩ := chain_window_spacelike_sharp d k T m0 m1 M hd hM (by omega) hp0 hp1
  have e : d / 2 + 1 = (d + 1) / 2 := by omega
  refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, fun dec => ?_⟩
  · have h := h1 hψ hnorm hp
    rwa [min_eq_left hdM] at h
  · have h := h3 dec
    rwa [e] at h

/-- **The exact timelike exponent of chain surgery.** For the chain surgery of `k + 1` distance-`d`
rotated surface-code patches with merge windows of at least `M ≤ d` rounds, `M` odd, under
location-wise depolarizing noise of strength `p ∈ [0, 1]`, let seam `j` be merged during exactly `M`
rounds `m0, …, m1` with `1 ≤ m0` and `m1 < T`. There is one reference syndrome `d₀` for which the
minimum-weight decoder reaches, on every input of the patches and below threshold, the Born law up
to `|faults| / (e Δ) · (2 e Δ)^M p^((M+1)/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`, and **no decoder** gets
the logical `|0⟩` input closer to its Born law than
`C(M, (M+1)/2) (p/16)^((M+1)/2) (1 - p)^((M+1)/2)`. Both are `Θ(p^((M+1)/2))`: the merge window, not
the distance, sets the exponent. -/
theorem chain_exact_exponent_time (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (hM : Windows k T m0 m1 M) (hM1 : 1 ≤ M) (hodd : M % 2 = 1) (hMd : M ≤ d) (j : Fin k)
    (hj0 : 1 ≤ m0 (j.val + 1)) (hj1 : m1 (j.val + 1) < T)
    (hL : m1 (j.val + 1) + 1 - m0 (j.val + 1) = M) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ},
        ψ ∈ (patchCode d k T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
              (detectorsTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelT (chainSched d k T m0 m1))
              (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
                (chainW d k T m0 m1)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ M * p ^ ((M + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
          (chainW d k T m0 m1)),
        ((M.choose
            ((M + 1) / 2) : ℕ) : ℝ) *
          ((p / 16) ^ ((M + 1) / 2) *
            (1 - p) ^ ((M + 1) / 2)) ≤
          tvDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
              (detectorsTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelT (chainSched d k T m0 m1)) dec d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d k) d) (T := T) (patchZ d k)
                  (patchZ_le_dual_bot d k))
                (star (zeroInput (S := rectSched (chainR d k) d) (T := T) (patchZ d k)
                  (patchZ_le_dual_bot d k))))
              (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) (zeroInput (S := rectSched (chainR d k) d) (T := T)
                (patchZ d k) (patchZ_le_dual_bot d k)))) := by
  obtain ⟨d₀, h1, h2, -⟩ := chain_window_sharp d k T m0 m1 M hd hM hM1 j hj0 hj1 hp0 hp1
  have e : M / 2 + 1 = (M + 1) / 2 := by omega
  refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, fun dec => ?_⟩
  · have h := h1 hψ hnorm hp
    rwa [min_eq_right hMd] at h
  · have h := h2 dec
    rwa [hL, e] at h

/-- **The exact spacelike exponent of `X`-type chain surgery.** For the `X`-type chain surgery of
`k + 1` distance-`d` rotated surface-code patches, `d` odd, with merge windows of at least `M ≥ d`
rounds, under location-wise depolarizing noise of strength `p ∈ [0, 1]`, there is one reference
syndrome `d₀` for which the minimum-weight decoder reaches, on every input of the patches and below
threshold, the Born law up to
`|faults| / (e Δ) · (2 e Δ)^d p^((d+1)/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`, and **no decoder** gets the
logical `|+⟩` input closer to its Born law than `C(d, (d+1)/2) (p/16)^((d+1)/2) (1 - p)^((d+1)/2)`.
Both are `Θ(p^((d+1)/2))`. -/
theorem chainX_exact_exponent (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (hodd : d % 2 = 1) (hM : Windows k T m0 m1 M) (hdM : d ≤ M) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ},
        ψ ∈ (patchHCode d k T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelHT (chainSched d k T m0 m1))
              (dem (circHT (chainSched d k T m0 m1))
                (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
                (faultModelHT (chainSched d k T m0 m1))).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ ((d + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (dem (circHT (chainSched d k T m0 m1))
          (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
          (faultModelHT (chainSched d k T m0 m1))),
        ((d.choose ((d + 1) / 2) : ℕ) : ℝ) * ((p / 16) ^ ((d + 1) / 2) * (1 - p) ^ ((d + 1) / 2)) ≤
          tvDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelHT (chainSched d k T m0 m1)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d k) d) T)
                (star (plusInput (rectSched (chainR d k) d) T)))
              (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) (plusInput (rectSched (chainR d k) d) T))) := by
  obtain ⟨d₀, h1, h3⟩ := chainX_window_spacelike_sharp d k T m0 m1 M hd hM (by omega) hp0 hp1
  have e : d / 2 + 1 = (d + 1) / 2 := by omega
  refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, fun dec => ?_⟩
  · have h := h1 hψ hnorm hp
    rwa [min_eq_left hdM] at h
  · have h := h3 dec
    rwa [e] at h

/-- **The exact timelike exponent of `X`-type chain surgery.** For the `X`-type chain surgery of
`k + 1` distance-`d` rotated surface-code patches with merge windows of at least `M ≤ d` rounds, `M`
odd, under location-wise depolarizing noise of strength `p ∈ [0, 1]`, let seam `j` be merged during
exactly `M` rounds `m0, …, m1` with `1 ≤ m0` and `m1 < T`. There is one reference syndrome `d₀` for
which the minimum-weight decoder reaches, on every input of the patches and below threshold, the
Born law up to `|faults| / (e Δ) · (2 e Δ)^M p^((M+1)/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`, and **no
decoder** gets the logical `|+⟩` input closer to its Born law than
`C(M, (M+1)/2) (p/16)^((M+1)/2) (1 - p)^((M+1)/2)`. Both are `Θ(p^((M+1)/2))`: the merge window, not
the distance, sets the exponent. -/
theorem chainX_exact_exponent_time (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (hM : Windows k T m0 m1 M) (hM1 : 1 ≤ M) (hodd : M % 2 = 1) (hMd : M ≤ d) (j : Fin k)
    (hj0 : 1 ≤ m0 (j.val + 1)) (hj1 : m1 (j.val + 1) < T)
    (hL : m1 (j.val + 1) + 1 - m0 (j.val + 1) = M) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) T → F2) → ℂ},
        ψ ∈ (patchHCode d k T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelHT (chainSched d k T m0 m1))
              (dem (circHT (chainSched d k T m0 m1))
                (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
                (faultModelHT (chainSched d k T m0 m1))).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ M * p ^ ((M + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (dem (circHT (chainSched d k T m0 m1))
          (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
          (faultModelHT (chainSched d k T m0 m1))),
        ((M.choose
            ((M + 1) / 2) : ℕ) : ℝ) *
          ((p / 16) ^ ((M + 1) / 2) *
            (1 - p) ^ ((M + 1) / 2)) ≤
          tvDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelHT (chainSched d k T m0 m1)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d k) d) T)
                (star (plusInput (rectSched (chainR d k) d) T)))
              (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) (plusInput (rectSched (chainR d k) d) T))) := by
  obtain ⟨d₀, h1, h2, -⟩ := chainX_window_sharp d k T m0 m1 M hd hM hM1 j hj0 hj1 hp0 hp1
  have e : M / 2 + 1 = (M + 1) / 2 := by omega
  refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, fun dec => ?_⟩
  · have h := h1 hψ hnorm hp
    rwa [min_eq_right hMd] at h
  · have h := h2 dec
    rwa [hL, e] at h

/-- The schedule of the `T`-round memory of one patch. -/
abbrev memSch (d T : ℕ) := chainSched d 0 T (fun _ => 0) (fun _ => 0)

/-- The comparisons left out in the `T`-round memory of one patch. -/
abbrev memEs (d T : ℕ) := chainE d 0 T (fun _ => 0) (fun _ => 0)

/-- The observables of the `T`-round memory of one patch. -/
noncomputable abbrev memWs (d T : ℕ) := chainW d 0 T (fun _ => 0) (fun _ => 0)

/-- **The exact error exponent of the surface-code `Z`-memory.** For the `T`-round
`Z`-basis memory of the distance-`d` rotated surface code, `d` odd, under location-wise
depolarizing noise of strength `p ∈ [0, 1]`, there is one reference syndrome `d₀` for which the
minimum-weight decoder reaches, on every input of the patch and below threshold, the Born law up to
`|faults| / (e Δ) · (2 e Δ)^d p^((d+1)/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`, and **no decoder** gets
the logical `|0⟩` input closer to its Born law than
`C(d, (d+1)/2) (p/16)^((d+1)/2) (1 - p)^((d+1)/2)`. Both are `Θ(p^((d+1)/2))`, for every number
of rounds. -/
theorem memory_exact_exponent (d T : ℕ) (hd : 1 ≤ d) (hodd : d % 2 = 1) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) T → F2) → ℂ},
        ψ ∈ (patchCode d 0 T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (memSch d T))
              (detectorsTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelT (memSch d T))
              (memDemTM (memSch d T) (memEs d T) (memWs d T)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
                (rectSched (chainR d 0) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ ((d + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (memDemTM (memSch d T) (memEs d T) (memWs d T)),
        ((d.choose ((d + 1) / 2) : ℕ) : ℝ) * ((p / 16) ^ ((d + 1) / 2) * (1 - p) ^ ((d + 1) / 2)) ≤
          tvDist (mixedDecodedOutLaw (circT (memSch d T))
              (detectorsTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelT (memSch d T)) dec d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d 0) d) (T := T) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))
                (star (zeroInput (S := rectSched (chainR d 0) d) (T := T) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))))
              (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) (zeroInput (S := rectSched (chainR d 0) d) (T := T)
                (patchZ d 0) (patchZ_le_dual_bot d 0)))) :=
  chain_exact_exponent d 0 T (fun _ => 0) (fun _ => 0) d hd hodd
    (fun _ h1 h2 => absurd h2 (by omega)) le_rfl hp0 hp1

/-- **The exact error exponent of the surface-code `X`-memory.** For the `T`-round
`X`-basis memory of the distance-`d` rotated surface code, `d` odd, under location-wise
depolarizing noise of strength `p ∈ [0, 1]`, there is one reference syndrome `d₀` for which the
minimum-weight decoder reaches, on every input of the patch and below threshold, the Born law up to
`|faults| / (e Δ) · (2 e Δ)^d p^((d+1)/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`, and **no decoder** gets
the logical `|+⟩` input closer to its Born law than
`C(d, (d+1)/2) (p/16)^((d+1)/2) (1 - p)^((d+1)/2)`. Both are `Θ(p^((d+1)/2))`, for every number
of rounds. -/
theorem memoryX_exact_exponent (d T : ℕ) (hd : 1 ≤ d) (hodd : d % 2 = 1) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) T → F2) → ℂ},
        ψ ∈ (patchHCode d 0 T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT (memSch d T))
              (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelHT (memSch d T))
              (dem (circHT (memSch d T))
                (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
                (faultModelHT (memSch d T))).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
                (rectSched (chainR d 0) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ ((d + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (dem (circHT (memSch d T))
          (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
          (faultModelHT (memSch d T))),
        ((d.choose ((d + 1) / 2) : ℕ) : ℝ) * ((p / 16) ^ ((d + 1) / 2) * (1 - p) ^ ((d + 1) / 2)) ≤
          tvDist (mixedDecodedOutLaw (circHT (memSch d T))
              (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelHT (memSch d T)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d 0) d) T)
                (star (plusInput (rectSched (chainR d 0) d) T)))
              (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) (plusInput (rectSched (chainR d 0) d) T))) :=
  chainX_exact_exponent d 0 T (fun _ => 0) (fun _ => 0) d hd hodd
    (fun _ h1 h2 => absurd h2 (by omega)) le_rfl hp0 hp1

end TVChain
