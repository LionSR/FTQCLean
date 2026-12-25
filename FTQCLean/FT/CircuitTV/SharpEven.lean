/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.SharpChain
import FTQCLean.FT.ExclusiveTie

/-!
# The exact error exponent at even distance

For even `d` the sharp cluster bound is `O(p^(d/2))` (`(d+1)/2 = d/2`), and the tie lower bound
(`MinWeightConverse.le_tvDist_mixedDecodedOutLaw_exclusive_tie`) applied to the `d` idle faults
on one column gives `C(d, d/2) (p/16)^(d/2) (1 - p)^(d/2) / 2` for every decoder. Together with
`FT/CircuitTV/SharpChain.lean` the decoded error of the surface-code memory and of lattice surgery
with windows of at least `d` rounds is `Θ(p^⌈d/2⌉)` for every distance `d`.

## Main results

* `TVExtraction.tvR_depol_logical_ge_tie`, `TVExtraction.tvRH_depol_logical_ge_tie`: the lower
  bound for every decoder at a tie.
* `TVChain.chain_window_spacelike_even`, `TVChain.chainX_window_spacelike_even`: the sharp
  spacelike sandwich at even distance.
* `TVChain.chain_exact_exponent_even`, `TVChain.memory_exact_exponent_even` and their `X` duals:
  the exact exponent `d/2` at even distance.
* `TVChain.memory_exact_exponent_ceil`, `TVChain.memoryX_exact_exponent_ceil`: **the decoded error
  of the surface-code memory is `Θ(p^⌈d/2⌉)` for every distance**.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open MinWeightConverse FTQCLean.Semantics

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]
variable {O : Type} [Fintype O] [DecidableEq O]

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
      tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
          (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
            (star (zeroInput (S := S.sh) (T := T) B hB))) (depolWeight S.sh T p))
        (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
          (zeroInput (S := S.sh) (T := T) B hB))) := by
  rw [zBornLaw_zeroInput]
  have hdet' : ∀ x, cleanDetObsProb (circT S) (detectorsTM S E W)
      (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
        (star (zeroInput (S := S.sh) (T := T) B hB))) x = if x = (d₀, 0) then 1 else 0 := by
    rintro ⟨d, o⟩
    by_cases hdd : d = d₀
    · subst hdd
      have hsum := sum_cleanDetObsProb_circT ⊥ B hB (zeroInput_mem (S := S.sh) (T := T) B hB) E
        W hWz hWX o
      rw [Finset.sum_eq_single d (fun d' _ hd' => hz d' o hd')
        (fun h => absurd (mem_univ _) h), zBornLaw_zeroInput] at hsum
      rw [hsum]
      simp [delta, Prod.ext_iff]
    · rw [hz d o hdd]
      simp [Prod.ext_iff, hdd]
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
      tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
          (vecMulVec (plusInput S.sh T)
            (star (plusInput S.sh T))) (depolWeight S.sh T p))
        (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
          (plusInput S.sh T))) := by
  rw [xBornLaw_plusInput]
  have hdet' : ∀ x, cleanDetObsProb (circHT S) (detectorsHTM S E W)
      (vecMulVec (plusInput S.sh T)
        (star (plusInput S.sh T))) x = if x = (d₀, 0) then 1 else 0 := by
    rintro ⟨d, o⟩
    by_cases hdd : d = d₀
    · subst hdd
      have hsum := sum_cleanDetObsProb_circHT ⊥ B hB (plusInput_mem (S := S.sh) (T := T) B hB) E
        W hWz hWX o
      rw [Finset.sum_eq_single d (fun d' _ hd' => hz d' o hd')
        (fun h => absurd (mem_univ _) h), xBornLaw_plusInput] at hsum
      rw [hsum]
      simp [delta, Prod.ext_iff]
    · rw [hz d o hdd]
      simp [Prod.ext_iff, hdd]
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
        (memDemTM S E W).IsLogical (F2.indicator G) → ∀ {k : ℕ}, G.card = 2 * k →
        ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (G.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) / 2 ≤
            tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec' d₀
                (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
                  (star (zeroInput (S := S.sh) (T := T) B hB))) (depolWeight S.sh T p))
              (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (zeroInput (S := S.sh) (T := T) B hB))) := by
  obtain ⟨d₀, hz⟩ := FlatCircuit.cleanDetObsProb_eq_zero_of_isDeterministic (O := O)
    (circT S) measHermitian_circT (detectorsTM S E W) (stateCodeB (S := S.sh) (T := T) ⊥ B hB)
    (detectorsTM_isDeterministic_B ⊥ B hB E W hdet)
    (fun d => isCommutingCheck_of_zSupp (zSupp_detRowE E d))
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_, fun dec' _ hG hlog _ hk _ hp0' hp1' =>
    tvR_depol_logical_ge_tie B hB E W hWz hWX dec' d₀
      (hz (zeroInput_mem (S := S.sh) (T := T) B hB)) hG hlog hk hp0' hp1'⟩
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
        (memDemTM S E W).IsLogical (F2.indicator G) → ∀ {k : ℕ}, G.card = 2 * k →
        ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (G.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) / 2 ≤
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
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_, fun dec' _ hG hlog _ hk _ hp0' hp1' =>
    tvRH_depol_logical_ge_tie B hB E W hWz hWX dec' d₀
      (hz (plusInput_mem (S := S.sh) (T := T) B hB)) hG hlog hk hp0' hp1'⟩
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

/-- **The sharp spacelike sandwich at even distance for chain surgery with arbitrary merge
windows.** For the chain surgery of `k + 1` distance-`d`, `d` even, rotated surface-code patches
with merge windows of at least `M ≥ 1` rounds, under location-wise depolarizing noise of strength
`p ∈ [0, 1]`, there is one reference syndrome `d₀` for which the minimum-weight decoder reaches the
sharp cluster bound `|faults| / (e Δ) · (2 e Δ)^m p^((m+1)/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`,
`m = min(d, M)`, below threshold, and no decoder gets the logical `|0⟩` input closer to its Born law
than `C(d, d/2) (p/16)^(d/2) (1 - p)^(d/2) / 2`. -/
theorem chain_window_spacelike_even (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (heven : d % 2 = 0) (hM : Windows k T m0 m1 M) (hM1 : 1 ≤ M) {p : ℝ} (hp0 : 0 ≤ p)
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
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ min d M * p ^ ((min d M + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
          (chainW d k T m0 m1)),
        ((d.choose (d / 2) : ℕ) : ℝ) * ((p / 16) ^ (d / 2) * (1 - p) ^ (d / 2)) / 2 ≤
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
  obtain ⟨d₀, hup, hlow⟩ := tvR_threshold_depol_logical_tie (patchZ d k) (patchZ_le_dual_bot d k)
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
      (k := d / 2) (by rw [hcard]; omega) hp0 hp1
    rw [e, hcard] at h
    exact h

/-- **The sharp spacelike sandwich at even distance for `X`-type chain surgery with arbitrary merge
windows.** For the `X`-type chain surgery of `k + 1` distance-`d`, `d` even, rotated surface-code
patches with merge windows of at least `M ≥ 1` rounds, under location-wise depolarizing noise of
strength `p ∈ [0, 1]`, there is one reference syndrome `d₀` for which the minimum-weight decoder
reaches the sharp cluster bound
`|faults| / (e Δ) · (2 e Δ)^m p^((m+1)/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`, `m = min(d, M)`, below
threshold, and no decoder gets the logical `|+⟩` input closer to its Born law than
`C(d, d/2) (p/16)^(d/2) (1 - p)^(d/2) / 2`. -/
theorem chainX_window_spacelike_even (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (heven : d % 2 = 0) (hM : Windows k T m0 m1 M) (hM1 : 1 ≤ M) {p : ℝ} (hp0 : 0 ≤ p)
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
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ min d M * p ^ ((min d M + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (dem (circHT (chainSched d k T m0 m1))
          (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
          (faultModelHT (chainSched d k T m0 m1))),
        ((d.choose (d / 2) : ℕ) : ℝ) * ((p / 16) ^ (d / 2) * (1 - p) ^ (d / 2)) / 2 ≤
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
  obtain ⟨d₀, hup, hlow⟩ := tvRH_threshold_depol_logical_tie (patchZ d k) (patchZ_le_dual_bot d k)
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
      (k := d / 2) (by rw [hcard]; omega) hp0 hp1
    rw [e, hcard] at h
    exact h

/-- **The exact spacelike exponent of chain surgery at even distance.** For the chain surgery of
`k + 1` distance-`d` rotated surface-code patches, `d` even, with merge windows of at least `M ≥ d`
rounds, under location-wise depolarizing noise of strength `p ∈ [0, 1]`, there is one reference
syndrome `d₀` for which the minimum-weight decoder reaches, on every input of the patches and below
threshold, the Born law up to `|faults| / (e Δ) · (2 e Δ)^d p^(d/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`,
and **no decoder** gets the logical `|0⟩` input closer to its Born law than
`C(d, d/2) (p/16)^(d/2) (1 - p)^(d/2) / 2`. Both are `Θ(p^(d/2))`. -/
theorem chain_exact_exponent_even (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (heven : d % 2 = 0) (hM : Windows k T m0 m1 M) (hdM : d ≤ M) {p : ℝ} (hp0 : 0 ≤ p)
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
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ (d / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
          (chainW d k T m0 m1)),
        ((d.choose (d / 2) : ℕ) : ℝ) * ((p / 16) ^ (d / 2) * (1 - p) ^ (d / 2)) / 2 ≤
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
  obtain ⟨d₀, h1, h3⟩ := chain_window_spacelike_even d k T m0 m1 M hd heven hM (by omega) hp0
    hp1
  have e : (d + 1) / 2 = d / 2 := by omega
  refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, h3⟩
  have h := h1 hψ hnorm hp
  rwa [min_eq_left hdM, e] at h

/-- **The exact spacelike exponent of `X`-type chain surgery at even distance.** For the `X`-type
chain surgery of `k + 1` distance-`d` rotated surface-code patches, `d` even, with merge windows of
at least `M ≥ d` rounds, under location-wise depolarizing noise of strength `p ∈ [0, 1]`, there is
one reference syndrome `d₀` for which the minimum-weight decoder reaches, on every input of the
patches and below threshold, the Born law up to
`|faults| / (e Δ) · (2 e Δ)^d p^(d/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`, and **no decoder** gets the
logical `|+⟩` input closer to its Born law than `C(d, d/2) (p/16)^(d/2) (1 - p)^(d/2) / 2`. Both are
`Θ(p^(d/2))`. -/
theorem chainX_exact_exponent_even (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (heven : d % 2 = 0) (hM : Windows k T m0 m1 M) (hdM : d ≤ M) {p : ℝ} (hp0 : 0 ≤ p)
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
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ (d / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (dem (circHT (chainSched d k T m0 m1))
          (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
          (faultModelHT (chainSched d k T m0 m1))),
        ((d.choose (d / 2) : ℕ) : ℝ) * ((p / 16) ^ (d / 2) * (1 - p) ^ (d / 2)) / 2 ≤
          tvDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelHT (chainSched d k T m0 m1)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d k) d) T)
                (star (plusInput (rectSched (chainR d k) d) T)))
              (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) (plusInput (rectSched (chainR d k) d) T))) := by
  obtain ⟨d₀, h1, h3⟩ := chainX_window_spacelike_even d k T m0 m1 M hd heven hM (by omega) hp0
    hp1
  have e : (d + 1) / 2 = d / 2 := by omega
  refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, h3⟩
  have h := h1 hψ hnorm hp
  rwa [min_eq_left hdM, e] at h

/-- **The exact error exponent of the surface-code `Z`-memory at even distance.** For the `T`-round
`Z`-basis memory of the distance-`d` rotated surface code, `d` even, under location-wise
depolarizing noise of strength `p ∈ [0, 1]`, there is one reference syndrome `d₀` for which the
minimum-weight decoder reaches, on every input of the patch and below threshold, the Born law up to
`|faults| / (e Δ) · (2 e Δ)^d p^(d/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`, and **no decoder** gets the
logical `|0⟩` input closer to its Born law than `C(d, d/2) (p/16)^(d/2) (1 - p)^(d/2) / 2`. Both are
`Θ(p^(d/2))`, for every number of rounds. -/
theorem memory_exact_exponent_even (d T : ℕ) (hd : 1 ≤ d) (heven : d % 2 = 0) {p : ℝ} (hp0 : 0 ≤ p)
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
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ (d / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (memDemTM (memSch d T) (memEs d T) (memWs d T)),
        ((d.choose (d / 2) : ℕ) : ℝ) * ((p / 16) ^ (d / 2) * (1 - p) ^ (d / 2)) / 2 ≤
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
  chain_exact_exponent_even d 0 T (fun _ => 0) (fun _ => 0) d hd heven
    (fun _ h1 h2 => absurd h2 (by omega)) le_rfl hp0 hp1

/-- **The exact error exponent of the surface-code `X`-memory at even distance.** For the `T`-round
`X`-basis memory of the distance-`d` rotated surface code, `d` even, under location-wise
depolarizing noise of strength `p ∈ [0, 1]`, there is one reference syndrome `d₀` for which the
minimum-weight decoder reaches, on every input of the patch and below threshold, the Born law up to
`|faults| / (e Δ) · (2 e Δ)^d p^(d/2) (1 + 2 e Δ) / (1 - 2 e Δ √p)`, and **no decoder** gets the
logical `|+⟩` input closer to its Born law than `C(d, d/2) (p/16)^(d/2) (1 - p)^(d/2) / 2`. Both are
`Θ(p^(d/2))`, for every number of rounds. -/
theorem memoryX_exact_exponent_even (d T : ℕ) (hd : 1 ≤ d) (heven : d % 2 = 0) {p : ℝ} (hp0 : 0 ≤ p)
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
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ (d / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (dem (circHT (memSch d T))
          (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
          (faultModelHT (memSch d T))),
        ((d.choose (d / 2) : ℕ) : ℝ) * ((p / 16) ^ (d / 2) * (1 - p) ^ (d / 2)) / 2 ≤
          tvDist (mixedDecodedOutLaw (circHT (memSch d T))
              (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelHT (memSch d T)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d 0) d) T)
                (star (plusInput (rectSched (chainR d 0) d) T)))
              (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) (plusInput (rectSched (chainR d 0) d) T))) :=
  chainX_exact_exponent_even d 0 T (fun _ => 0) (fun _ => 0) d hd heven
    (fun _ h1 h2 => absurd h2 (by omega)) le_rfl hp0 hp1

/-- **The exact error exponent `⌈d/2⌉` of the surface-code `Z`-memory.** For the `T`-round `Z`-basis
memory of the distance-`d` rotated surface code under location-wise depolarizing noise of strength
`p ∈ [0, 1]`, there is one reference syndrome `d₀` for which the minimum-weight decoder reaches, on
every input of the patch and below threshold, the Born law up to
`|faults| / (e Δ) · (2 e Δ)^d p^⌈d/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`, and **no decoder** gets the
logical `|0⟩` input closer to its Born law than `C(d, ⌈d/2⌉) (p/16)^⌈d/2⌉ (1 - p)^⌈d/2⌉ / 2`. The
decoded error is `Θ(p^⌈d/2⌉)` for every distance and every number of rounds. -/
theorem memory_exact_exponent_ceil (d T : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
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
        ((d.choose ((d + 1) / 2) : ℕ) : ℝ) * ((p / 16) ^ ((d + 1) / 2) * (1 - p) ^ ((d + 1) / 2)) /
          2 ≤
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
                (patchZ d 0) (patchZ_le_dual_bot d 0)))) := by
  rcases Nat.mod_two_eq_zero_or_one d with he | ho
  · rw [show (d + 1) / 2 = d / 2 by omega]
    exact memory_exact_exponent_even d T hd he hp0 hp1
  · obtain ⟨d₀, h1, h2⟩ := memory_exact_exponent d T hd ho hp0 hp1
    refine ⟨d₀, h1, fun dec => le_trans ?_ (h2 dec)⟩
    have h0 : (0 : ℝ) ≤ 1 - p := by linarith
    have := mul_nonneg (Nat.cast_nonneg (d.choose ((d + 1) / 2)) : (0 : ℝ) ≤ _)
      (mul_nonneg (pow_nonneg (div_nonneg hp0 (by norm_num : (0 : ℝ) ≤ 16)) ((d + 1) / 2))
        (pow_nonneg h0 ((d + 1) / 2)))
    linarith

/-- **The exact error exponent `⌈d/2⌉` of the surface-code `X`-memory.** For the `T`-round `X`-basis
memory of the distance-`d` rotated surface code under location-wise depolarizing noise of strength
`p ∈ [0, 1]`, there is one reference syndrome `d₀` for which the minimum-weight decoder reaches, on
every input of the patch and below threshold, the Born law up to
`|faults| / (e Δ) · (2 e Δ)^d p^⌈d/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`, and **no decoder** gets the
logical `|+⟩` input closer to its Born law than `C(d, ⌈d/2⌉) (p/16)^⌈d/2⌉ (1 - p)^⌈d/2⌉ / 2`. The
decoded error is `Θ(p^⌈d/2⌉)` for every distance and every number of rounds. -/
theorem memoryX_exact_exponent_ceil (d T : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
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
        ((d.choose ((d + 1) / 2) : ℕ) : ℝ) * ((p / 16) ^ ((d + 1) / 2) * (1 - p) ^ ((d + 1) / 2)) /
          2 ≤
          tvDist (mixedDecodedOutLaw (circHT (memSch d T))
              (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelHT (memSch d T)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d 0) d) T)
                (star (plusInput (rectSched (chainR d 0) d) T)))
              (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) (plusInput (rectSched (chainR d 0) d) T))) := by
  rcases Nat.mod_two_eq_zero_or_one d with he | ho
  · rw [show (d + 1) / 2 = d / 2 by omega]
    exact memoryX_exact_exponent_even d T hd he hp0 hp1
  · obtain ⟨d₀, h1, h2⟩ := memoryX_exact_exponent d T hd ho hp0 hp1
    refine ⟨d₀, h1, fun dec => le_trans ?_ (h2 dec)⟩
    have h0 : (0 : ℝ) ≤ 1 - p := by linarith
    have := mul_nonneg (Nat.cast_nonneg (d.choose ((d + 1) / 2)) : (0 : ℝ) ≤ _)
      (mul_nonneg (pow_nonneg (div_nonneg hp0 (by norm_num : (0 : ℝ) ≤ 16)) ((d + 1) / 2))
        (pow_nonneg h0 ((d + 1) / 2)))
    linarith

end TVChain
