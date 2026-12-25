/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.ChainXTimelike
import FTQCLean.FT.SharpExponent
import FTQCLean.FT.ExclusiveTie

/-!
# Sharp bounds from the logicals of the detector error model

With the sharp cluster bound (`ComposableFT.qicCircuit_decoded_tv_le_random_ceil`) the decoded
error of minimum-weight decoding is `O(p^⌈N/2⌉)` for a time-varying extraction circuit whose
detector error model has distance at least `N`. A logical `G` with its mechanisms at distinct
locations bounds every decoder from below by `C(|G|, k) (p/16)^k (1 - p)^k` for `|G| < 2k`, and by
half of this at a tie `|G| = 2k` (`MinWeightConverse.le_tvDist_mixedDecodedOutLaw_exclusive_tie`).

## Main results

* `TVExtraction.tvR_threshold_depol_logical_ceil`,
  `TVExtraction.tvRH_threshold_depol_logical_ceil`: the sharp cluster bound and the logical lower
  bound, with one reference syndrome.
* `TVExtraction.tvR_depol_logical_ge_tie`, `TVExtraction.tvRH_depol_logical_ge_tie`: the lower
  bound for every decoder at a tie.
* `TVExtraction.tvR_threshold_depol_logical_tie`, `TVExtraction.tvRH_threshold_depol_logical_tie`:
  the sharp cluster bound and the lower bound at a tie.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open MinWeightConverse FTQCLean.Semantics

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]
variable {O : Type} [Fintype O] [DecidableEq O]

/-- **The sharp cluster bound at the reference syndrome** (`exists_refSyndrome`): the form of
`tvR_born_le` with the exponent `⌈D/2⌉`. -/
theorem tvR_born_le_ceil (A B : LinearCode F2 V) (hAB : B ≤ A.dual) (hsub : S.IsSub)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {D : ℕ} (hD1 : 1 ≤ D) (hdist : (memDemTM S E W).DistGE D)
    {dec : Decoder (memDemTM S E W)} (hdec : dec.IsClusterHalving)
    {d₀ : Fin (T + 2) × Fin S.sh.nZ → F2} {ψ : (Qb V S.sh T → F2) → ℂ}
    (hψ : ψ ∈ (stateCodeB (S := S.sh) (T := T) A B hAB).codeSpace) (hz : ∀ d o, d ≠ d₀ →
      cleanDetObsProb (circT S) (detectorsTM S E W) (vecMulVec ψ (star ψ)) (d, o) = 0)
    (hnorm : star ψ ⬝ᵥ ψ = 1) {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic wt (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹) :
    statDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
        (vecMulVec ψ (star ψ)) wt)
      (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
      (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
          (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
        (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ D * p ^ ((D + 1) / 2) *
        (1 + 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) /
        (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) := by
  rw [← cleanObsLaw_circT A B hAB hψ E W hWz hWX hz]
  exact qicCircuit_decoded_tv_le_random_ceil (circT S) (detectorsTM S E W) (faultModelT S)
    hdec (degree_memDemTM_le hsub E hconst W hX hZ) (one_le_memDelta _ _ _) hdist hD1 _ d₀ hz
    (isProbDist_cleanObsLaw (circT S) measHermitian_circT _ hnorm d₀ hz) hw hp0 hp

/-- **The sharp cluster bound for the dual circuit at the reference syndrome**
(`exists_refSyndromeH`). -/
theorem tvRH_born_le_ceil (A B : LinearCode F2 V) (hAB : B ≤ A.dual) (hsub : S.IsSub)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {D : ℕ} (hD1 : 1 ≤ D) (hdist : (memDemTM S E W).DistGE D)
    {dec : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S))}
    (hdec : dec.IsClusterHalving)
    {d₀ : Fin (T + 2) × Fin S.sh.nZ → F2} {ψ : (Qb V S.sh T → F2) → ℂ}
    (hψ : ψ ∈ (stateHCodeB (S := S.sh) (T := T) A B hAB).codeSpace) (hz : ∀ d o, d ≠ d₀ →
      cleanDetObsProb (circHT S) (detectorsHTM S E W) (vecMulVec ψ (star ψ)) (d, o) = 0)
    (hnorm : star ψ ⬝ᵥ ψ = 1) {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic wt (fun _ => p)) (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹) :
    statDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
        (vecMulVec ψ (star ψ)) wt)
      (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
      (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
          (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
        (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ D * p ^ ((D + 1) / 2) *
        (1 + 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) /
        (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) := by
  have hdem := dem_circHT (S := S) E W
  rw [← cleanObsLaw_circHT A B hAB hψ E W hWz hWX hz]
  exact qicCircuit_decoded_tv_le_random_ceil (circHT S) (detectorsHTM S E W) (faultModelHT S)
    hdec (by rw [hdem]; exact degree_memDemTM_le hsub E hconst W hX hZ) (one_le_memDelta _ _ _)
    (by rw [hdem]; exact hdist) hD1 _ d₀ hz
    (isProbDist_cleanObsLaw (circHT S) measHermitian_circHT _ hnorm d₀ hz) hw hp0 hp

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
          statDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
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
            statDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec' d₀
                (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
                  (star (zeroInput (S := S.sh) (T := T) B hB))) (depolWeight S.sh T p))
              (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (zeroInput (S := S.sh) (T := T) B hB))) := by
  obtain ⟨d₀, hz⟩ := exists_refSyndrome ⊥ B hB E hdet W
  exact ⟨d₀, fun hψ hnorm _ _ hw hp0 hp =>
    tvR_born_le_ceil ⊥ B hB hsub E hconst W hWz hWX hX hZ hN1 hd
      hmin.isClusterHalving hψ (hz hψ) hnorm hw hp0 hp,
    fun dec' _ hG hlog _ hk hkG _ hp0' hp1' =>
      tvR_depol_logical_ge B hB E W hWz hWX dec' d₀ (hz (zeroInput_mem (S := S.sh) (T := T) B hB))
      hG hlog hk hkG hp0' hp1'⟩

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
          statDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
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
            statDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec' d₀
                (vecMulVec (plusInput S.sh T)
                  (star (plusInput S.sh T))) (depolWeight S.sh T p))
              (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (plusInput S.sh T))) := by
  obtain ⟨d₀, hz⟩ := exists_refSyndromeH ⊥ B hB E hdet W
  exact ⟨d₀, fun hψ hnorm _ _ hw hp0 hp =>
    tvRH_born_le_ceil ⊥ B hB hsub E hconst W hWz hWX hX hZ hN1 hd
      hmin.isClusterHalving hψ (hz hψ) hnorm hw hp0 hp,
    fun dec' _ hG hlog _ hk hkG _ hp0' hp1' =>
      tvRH_depol_logical_ge B hB E W hWz hWX dec' d₀
      (hz (plusInput_mem (S := S.sh) (T := T) B hB)) hG hlog hk hkG hp0' hp1'⟩

/-- Half of the depolarizing weight `C(n, k) (p/16)^k (1 - p)^k` is at most this weight. -/
theorem half_choose_mul_le (n k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (n.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) / 2 ≤
      (n.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) :=
  half_le_self (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (pow_nonneg (by linarith) k) (pow_nonneg (by linarith) k)))

/-- **The lower bound for every decoder and every logical, at a tie.** Let `G` be a nontrivial
logical of the detector error model with its mechanisms at distinct locations. For every decoder and
every reference syndrome `d₀` of the logical `|0⟩` input, under depolarizing noise of strength
`p ∈ [0, 1]`, the decoded law is at least `C(|G|, k) (p/16)^k (1 - p)^k` away from the Born law, for
`|G| = 2k`, up to the factor `1/2`. -/
theorem tvR_depol_logical_ge_tie (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) (dec : Decoder (memDemTM S E W))
    (d₀ : Fin (T + 2) × Fin S.sh.nZ → F2)
    (hz : ∀ d o, d ≠ d₀ → cleanDetObsProb (circT S) (detectorsTM S E W)
      (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
        (star (zeroInput (S := S.sh) (T := T) B hB))) (d, o) = 0)
    {G : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T)}
    (hG : Set.InjOn (mechLoc (S := S.sh) (T := T)) (G : Set (Mech V S.sh.nX S.sh.nZ S.sh.W T)))
    (hlog : (memDemTM S E W).IsLogical (F2.indicator G)) {k : ℕ} (hk : G.card = 2 * k)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (G.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) / 2 ≤
      statDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
          (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
            (star (zeroInput (S := S.sh) (T := T) B hB))) (depolWeight S.sh T p))
        (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
          (zeroInput (S := S.sh) (T := T) B hB))) := by
  rw [zBornLaw_zeroInput]
  have hdet' := cleanDetObsProb_zeroInput B hB E W hWz hWX hz
  exact le_tvDist_mixedDecodedOutLaw_exclusive_tie _ _ _ dec _ d₀ 0 hdet' hG hlog hk
    (r := p / 16) (p := p) (by positivity) hp1 (sum_fiber_mechLoc_le hp0)

/-- **The lower bound for every decoder and every logical, at a tie.** Let `G` be a nontrivial
logical of the detector error model with its mechanisms at distinct locations. For every decoder and
every reference syndrome `d₀` of the logical `|+⟩` input, under depolarizing noise of strength
`p ∈ [0, 1]`, the decoded law is at least `C(|G|, k) (p/16)^k (1 - p)^k` away from the Born law, for
`|G| = 2k`, up to the factor `1/2`. -/
theorem tvRH_depol_logical_ge_tie (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0)
    (dec : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S)))
    (d₀ : Fin (T + 2) × Fin S.sh.nZ → F2)
    (hz : ∀ d o, d ≠ d₀ → cleanDetObsProb (circHT S) (detectorsHTM S E W)
      (vecMulVec (plusInput S.sh T)
        (star (plusInput S.sh T))) (d, o) = 0)
    {G : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T)}
    (hG : Set.InjOn (mechLoc (S := S.sh) (T := T)) (G : Set (Mech V S.sh.nX S.sh.nZ S.sh.W T)))
    (hlog : (memDemTM S E W).IsLogical (F2.indicator G)) {k : ℕ} (hk : G.card = 2 * k)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (G.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) / 2 ≤
      statDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
          (vecMulVec (plusInput S.sh T)
            (star (plusInput S.sh T))) (depolWeight S.sh T p))
        (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
          (plusInput S.sh T))) := by
  rw [xBornLaw_plusInput]
  have hdet' := cleanDetObsProb_plusInput B hB E W hWz hWX hz
  exact le_tvDist_mixedDecodedOutLaw_exclusive_tie _ _ _ dec _ d₀ 0 hdet' hG
    (by rw [dem_circHT (S := S) E W]; exact hlog) hk
    (r := p / 16) (p := p) (by positivity) hp1 (sum_fiber_mechLoc_le hp0)

/-- **The sharp cluster bound and a lower bound for every decoder, at a tie.** There is one
reference syndrome `d₀` for which both of the following hold.
* Upper bound for minimum-weight decoding: on every input `ψ` of the code, below threshold, the
  decoded law is the Born law of the observables up to the cluster bound
  `|faults| / (e Δ) · (2 e Δ)^N p^((N+1)/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`.
* Lower bound for every decoder: on the logical `|0⟩` input under depolarizing noise of strength
  `p ∈ [0, 1]`, the decoded law is at least `C(2k, k) (p/16)^k (1 - p)^k / 2` away from the Born
  law, for every nontrivial logical `G` with `2k` mechanisms at distinct locations, up to the
  factor `1/2`. -/
theorem tvR_threshold_depol_logical_tie (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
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
          statDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ N * p ^ ((N + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (memDemTM S E W)) {G : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T)},
        Set.InjOn (mechLoc (S := S.sh) (T := T)) (G : Set (Mech V S.sh.nX S.sh.nZ S.sh.W T)) →
        (memDemTM S E W).IsLogical (F2.indicator G) → ∀ {k : ℕ}, G.card = 2 * k →
        ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (G.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) / 2 ≤
            statDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec' d₀
                (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
                  (star (zeroInput (S := S.sh) (T := T) B hB))) (depolWeight S.sh T p))
              (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (zeroInput (S := S.sh) (T := T) B hB))) := by
  obtain ⟨d₀, hz⟩ := exists_refSyndrome ⊥ B hB E hdet W
  exact ⟨d₀, fun hψ hnorm _ _ hw hp0 hp =>
    tvR_born_le_ceil ⊥ B hB hsub E hconst W hWz hWX hX hZ hN1 hd
      hmin.isClusterHalving hψ (hz hψ) hnorm hw hp0 hp,
    fun dec' _ hG hlog _ hk _ hp0' hp1' =>
      tvR_depol_logical_ge_tie B hB E W hWz hWX dec' d₀
      (hz (zeroInput_mem (S := S.sh) (T := T) B hB)) hG hlog hk hp0' hp1'⟩

/-- **The sharp cluster bound and a lower bound for every decoder, at a tie.** There is one
reference syndrome `d₀` for which both of the following hold.
* Upper bound for minimum-weight decoding: on every input `ψ` of the code, below threshold, the
  decoded law is the Born law of the observables up to the cluster bound
  `|faults| / (e Δ) · (2 e Δ)^N p^((N+1)/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`.
* Lower bound for every decoder: on the logical `|+⟩` input under depolarizing noise of strength
  `p ∈ [0, 1]`, the decoded law is at least `C(2k, k) (p/16)^k (1 - p)^k / 2` away from the Born
  law, for every nontrivial logical `G` with `2k` mechanisms at distinct locations, up to the
  factor `1/2`. -/
theorem tvRH_threshold_depol_logical_tie (B : LinearCode F2 V)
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
          statDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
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
        (memDemTM S E W).IsLogical (F2.indicator G) → ∀ {k : ℕ}, G.card = 2 * k →
        ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (G.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) / 2 ≤
            statDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec' d₀
                (vecMulVec (plusInput S.sh T)
                  (star (plusInput S.sh T))) (depolWeight S.sh T p))
              (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (plusInput S.sh T))) := by
  obtain ⟨d₀, hz⟩ := exists_refSyndromeH ⊥ B hB E hdet W
  exact ⟨d₀, fun hψ hnorm _ _ hw hp0 hp =>
    tvRH_born_le_ceil ⊥ B hB hsub E hconst W hWz hWX hX hZ hN1 hd
      hmin.isClusterHalving hψ (hz hψ) hnorm hw hp0 hp,
    fun dec' _ hG hlog _ hk _ hp0' hp1' =>
      tvRH_depol_logical_ge_tie B hB E W hWz hWX dec' d₀
      (hz (plusInput_mem (S := S.sh) (T := T) B hB)) hG hlog hk hp0' hp1'⟩

end TVExtraction
