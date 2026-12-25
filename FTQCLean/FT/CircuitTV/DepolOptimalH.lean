/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.ChainXTimelike
import FTQCLean.FT.CircuitTV.MemoryOptimal

/-!
# The decoded error exponent of `X`-type lattice surgery

The Hadamard dual of `FT/CircuitTV/DepolOptimal.lean` and of the general bounds of
`FT/CircuitTV/MemoryOptimal.lean`. Under depolarizing noise of strength `p`, no decoder of the
`X`-type chain surgery of `k + 1` distance-`d` patches (`X`-basis memory for `k = 0`) gets the
logical `|+⟩` input closer to its Born law than `C(d, d/2+1) (p/16)^(d/2+1) (1 - p)^(d/2+1)`, while
minimum-weight decoding reaches `(2 e Δ √p)^d` below threshold.

## Main results

* `TVExtraction.tvRH_any_ge`: the lower bound for every decoder on the logical `|+⟩` input.
* `TVExtraction.tvRH_threshold_optimal`: the cluster bound for minimum-weight decoding and the
  lower bound for every decoder, with one reference syndrome.
* `TVChain.chainXR_exponent_depol`: **the decoded error exponent of `X`-type chain surgery**.
* `TVChain.chainXR_threshold_optimal_depol`, `TVChain.chainXR_two_sided_depol`: the same bounds
  with the weight `(1 - p)^L` of a fault path of the circuit (`L` the number of locations), for
  every decoder and for the minimum-weight decoder.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open MinWeightConverse FTQCLean.Semantics

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]
variable {O : Type} [Fintype O] [DecidableEq O]

/-- **The lower bound for every decoder on the logical `|+⟩` input.** Let `X` be a logical `X`
operator (orthogonal to `B`, odd overlap with an observable) and `|X| < 2k`. For every decoder,
every reference syndrome `d₀` of the logical `|0⟩` input and every noise distribution `w`, the
decoded law is, away from the Born law, at least the sum over the `k`-subsets `Y ⊆ X` of
`min (w (idle faults on Y)) (w (idle faults on X \ Y))`. -/
theorem tvRH_any_ge (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0)
    (dec : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S)))
    (d₀ : Fin (T + 2) × Fin S.sh.nZ → F2)
    (hz : ∀ d o, d ≠ d₀ → cleanDetObsProb (circHT S) (detectorsHTM S E W)
      (vecMulVec (plusInput S.sh T)
        (star (plusInput S.sh T))) (d, o) = 0)
    {X : Finset V} (hXB : F2.indicator X ∈ B.dual) {o₁ : O}
    (ho : dReg (W o₁) 0 ⬝ᵥ F2.indicator X ≠ 0) {k : ℕ} (hk : X.card < 2 * k)
    {w : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {q : Mech V S.sh.nX S.sh.nZ S.sh.W T → ℝ}
    (hw : IsLocalStochastic w q) :
    ∑ Y ∈ X.powersetCard k, min (w (idleSet S Y)) (w (idleSet S (X \ Y))) ≤
      statDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
          (vecMulVec (plusInput S.sh T)
            (star (plusInput S.sh T))) w)
        (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
          (plusInput S.sh T))) := by
  rw [xBornLaw_plusInput, sum_powersetCard_idleSet X k fun F F' => min (w F) (w F')]
  exact le_tvDist_mixedDecodedOutLaw_powersetCard _ _ _ dec _ d₀ 0
    (cleanDetObsProb_plusInput B hB E W hWz hWX hz) hw.nonneg hw.sum_eq_one
    (by rw [dem_circHT (S := S) E W]; exact isLogical_idleSet B E hdet W hWz hXB ho)
    ((card_idleSet (S := S) X).trans_lt hk)

/-- **Threshold and optimality.** There is one reference syndrome `d₀` for which both of the
following hold.
* Upper bound for minimum-weight decoding: on every input `ψ` of the code, below threshold, the
  decoded law is the Born law of the observables up to the cluster bound
  `|faults| / (e Δ) · (2 e Δ √p)^N / (1 - 2 e Δ √p)`.
* Lower bound for every decoder: on the logical `|+⟩` input, the decoded law is, away from the
  Born law, at least `∑_Y min (w(idle Y), w(idle (X \ Y)))` over the `k`-subsets of any logical
  `X` with `|X| < 2k`. -/
theorem tvRH_threshold_optimal (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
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
          statDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) ^ N /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S))) {X : Finset V},
        F2.indicator X ∈ B.dual →
        ∀ {o₁ : O}, dReg (W o₁) 0 ⬝ᵥ F2.indicator X ≠ 0 → ∀ {k : ℕ}, X.card < 2 * k →
        ∀ {w : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ}
          {q : Mech V S.sh.nX S.sh.nZ S.sh.W T → ℝ}, IsLocalStochastic w q →
          ∑ Y ∈ X.powersetCard k, min (w (idleSet S Y)) (w (idleSet S (X \ Y))) ≤
            statDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec' d₀
                (vecMulVec (plusInput S.sh T)
                  (star (plusInput S.sh T))) w)
              (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (plusInput S.sh T))) := by
  obtain ⟨d₀, hz⟩ := exists_refSyndromeH ⊥ B hB E hdet W
  exact ⟨d₀, fun hψ hnorm _ _ hw hp0 hp =>
    tvRH_born_le ⊥ B hB hsub E hconst W hWz hWX hX hZ hN1 hd
      hmin.isClusterHalving hψ (hz hψ) hnorm hw hp0 hp,
    fun dec' _ hXB _ ho _ hk _ _ hw =>
      tvRH_any_ge B hB E hdet W hWz hWX dec' d₀ (hz (plusInput_mem (S := S.sh) (T := T) B hB)) hXB
      ho hk hw⟩

end TVExtraction

namespace TVChain

/-- **The decoded error exponent of `X`-type chain lattice surgery.** For the `X`-type chain
surgery of `k + 1` distance-`d` rotated surface-code patches (`X`-basis memory for `k = 0`) under
location-wise depolarizing noise of strength `p ∈ [0, 1]`, there is one reference syndrome `d₀`
for which:
* the minimum-weight decoder reaches, on every input `ψ` of the patches and below threshold, the
  Born law of `X_j ⊗ X_{j+1}` and `X_j` up to `|faults| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`;
* **no decoder** gets the logical `|+⟩` input closer to its Born law than
  `C(d, d/2+1) (p/16)^(d/2+1) (1 - p)^(d/2+1)`.

Both bounds are `p^Θ(d)` with constants independent of `d`, up to the polynomial factor
`|faults|` of the upper bound: the decoded error decays exactly exponentially in the distance,
and no decoder improves the exponent beyond `d/2 + 1`. -/
theorem chainXR_exponent_depol (d k : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (3 * d) → F2) → ℂ},
        ψ ∈ (patchHCode d k (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circHT (chS d k))
              (detectorsHTM (chS d k) (chE d k) (chW d k))
              (faultModelHT (chS d k)) (chDemH d k).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d k) d) (3 * d) p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 (3 * d)) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (chDemH d k),
        ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) * (1 - p) ^ (d / 2 + 1)) ≤
          statDist (mixedDecodedOutLaw (circHT (chS d k))
              (detectorsHTM (chS d k) (chE d k) (chW d k))
              (faultModelHT (chS d k)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d k) d) (3 * d))
                (star (plusInput (rectSched (chainR d k) d) (3 * d))))
              (depolWeight (rectSched (chainR d k) d) (3 * d) p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) (plusInput (rectSched (chainR d k) d) (3 * d)))) := by
  have hw := isLocalStochastic_depolWeight (S := rectSched (chainR d k) d) (T := 3 * d) hp0 hp1
  have hM := windows_ghz d k
  have hW := chainW_detCond_bot hd hM
  obtain ⟨d₀, hup, hlow⟩ := tvRH_threshold_depol_logical (patchZ d k) (patchZ_le_dual_bot d k)
    cut_isSub (chE d k) cut_constAt detCond_patchZ _ (fun o => (hW o).1) (fun o => (hW o).2.2)
    card_sX_le card_sZ_le hd (distGE_chS hd k) (DistProblem.isMinWeight_minWeightDecoder _)
  rw [dataZ_dReg_chainW hd hM] at hup hlow
  obtain ⟨G, hG, hlog, hcard⟩ := exists_spacelike_logical hd hM
  refine ⟨d₀, fun hψ hnorm hp => hup hψ hnorm hw hp0 hp, fun dec => ?_⟩
  have h := hlow dec hG hlog (k := d / 2 + 1) (by omega) (by omega) hp0 hp1
  rwa [hcard] at h

/-- **Threshold and optimality for `X`-type chain lattice surgery.** For the `X`-type chain
surgery of `k + 1` distance-`d` rotated surface-code patches under location-wise depolarizing
noise of strength `p ∈ [0, 1]`, there is one reference syndrome `d₀` for which:
* the minimum-weight decoder reaches, on every input `ψ` of the patches and below threshold, the
  Born law of `X_j ⊗ X_{j+1}` and `X_j` up to `|faults| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`;
* **no decoder** gets the logical `|+⟩` input closer to its Born law than
  `C(d, d/2+1) (p/16)^(d/2+1) (1 - p)^L`.

Below threshold the decoded error therefore decays as `p^Θ(d)`, and no decoder beats the
exponent `d/2 + 1`. -/
theorem chainXR_threshold_optimal_depol (d k : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (3 * d) → F2) → ℂ},
        ψ ∈ (patchHCode d k (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circHT (chS d k))
              (detectorsHTM (chS d k) (chE d k) (chW d k))
              (faultModelHT (chS d k)) (chDemH d k).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d k) d) (3 * d) p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 (3 * d)) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (chDemH d k),
        ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) *
            (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
              Loc (RQ (chainR d k) d) (rectSched (chainR d k) d))) ≤
          statDist (mixedDecodedOutLaw (circHT (chS d k))
              (detectorsHTM (chS d k) (chE d k) (chW d k))
              (faultModelHT (chS d k)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d k) d) (3 * d))
                (star (plusInput (rectSched (chainR d k) d) (3 * d))))
              (depolWeight (rectSched (chainR d k) d) (3 * d) p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) (plusInput (rectSched (chainR d k) d) (3 * d)))) := by
  obtain ⟨d₀, hup, hlow⟩ := chainXR_exponent_depol d k hd hp0 hp1
  exact ⟨d₀, hup, fun dec => (choose_mul_pow_card_le hd k (by omega) _ hp0 hp1).trans (hlow dec)⟩

/-- **The two-sided threshold bound for `X`-type chain lattice surgery under depolarizing
noise.** For the `X`-type chain surgery of `k + 1` distance-`d` patches with minimum-weight
decoding, under location-wise depolarizing noise of strength `p`, there is one reference
syndrome `d₀` for which:
* on every input `ψ` of the patches, if `p` is below threshold, the decoded law is the Born law
  of `X_j ⊗ X_{j+1}` and `X_j` up to `|faults| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`;
* on the logical `|+⟩` input, the decoded law is at least
  `C(d, ⌊d/2⌋ + 1) (p/16)^(⌊d/2⌋ + 1) (1 - p)^L` away from the Born law (`L` the number of
  locations): the error really is of order `p^(d/2)`, no smaller. -/
theorem chainXR_two_sided_depol (d k : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (3 * d) → F2) → ℂ},
        ψ ∈ (patchHCode d k (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circHT (chS d k))
            (detectorsHTM (chS d k) (chE d k) (chW d k))
              (faultModelHT (chS d k)) (chDemH d k).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d k) d) (3 * d) p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 (3 * d)) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) *
          (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
            Loc (RQ (chainR d k) d) (rectSched (chainR d k) d))) ≤
        statDist (mixedDecodedOutLaw (circHT (chS d k)) (detectorsHTM (chS d k) (chE d k) (chW d k))
            (faultModelHT (chS d k)) (chDemH d k).minWeightDecoder d₀
            (vecMulVec (plusInput (rectSched (chainR d k) d) (3 * d))
              (star (plusInput (rectSched (chainR d k) d) (3 * d))))
            (depolWeight (rectSched (chainR d k) d) (3 * d) p))
          (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
            (chainLog d k o)) (plusInput (rectSched (chainR d k) d) (3 * d)))) := by
  obtain ⟨d₀, hup, hlow⟩ := chainXR_threshold_optimal_depol d k hd hp0 hp1
  exact ⟨d₀, hup, hlow _⟩

end TVChain
