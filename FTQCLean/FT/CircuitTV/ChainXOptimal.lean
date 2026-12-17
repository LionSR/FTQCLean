/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.ChainOptimal
import FTQCLean.FT.CircuitTV.ChainXConverse

/-!
# Threshold and optimality for `X`-type lattice surgery

The Hadamard dual of `FT/CircuitTV/ChainOptimal.lean`. Below threshold, minimum-weight decoding of
the `X`-type chain surgery of `k + 1` distance-`d` patches reaches the cluster bound
`(2 e Δ √p)^d`. Under depolarizing noise, no decoder gets the logical `|+⟩` input closer to its
Born law than `C(d, d/2+1) (p/16)^(d/2+1) (1 - p)^L`. The case `k = 0` is the `X`-basis
surface-code memory.

## Main results

* `TVExtraction.tvRH_any_ge`: the lower bound for every decoder on the logical `|+⟩` input.
* `TVExtraction.tvRH_threshold_optimal`: the cluster bound for minimum-weight decoding and the
  lower bound for every decoder, with one reference syndrome.
* `TVChain.chainXR_threshold_optimal_depol`: the instance for `X`-type chain surgery under
  depolarizing noise.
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
      tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
          (vecMulVec (plusInput S.sh T)
            (star (plusInput S.sh T))) w)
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
  have hsub : ∀ F ∈ (X.powersetCard k).image (idleSet S), F ⊆ idleSet S X := by
    intro F hF
    obtain ⟨Y, hY, rfl⟩ := mem_image.1 hF
    exact image_subset_image (mem_powersetCard.1 hY).1
  have hcardB : ∀ F ∈ (X.powersetCard k).image (idleSet S), F.card = k := by
    intro F hF
    obtain ⟨Y, hY, rfl⟩ := mem_image.1 hF
    rw [card_idleSet, (mem_powersetCard.1 hY).2]
  have hcardX := card_idleSet (S := S) X
  have hπ : ∀ F₁ ∈ (X.powersetCard k).image (idleSet S), ∀ F₂ ∈ (X.powersetCard k).image
      (idleSet S), idleSet S X \ F₁ = idleSet S X \ F₂ → F₁ = F₂ := by
    intro F₁ h₁ F₂ h₂ h
    have e := congrArg (idleSet S X \ ·) h
    rwa [Finset.sdiff_sdiff_eq_self (hsub F₁ h₁), Finset.sdiff_sdiff_eq_self (hsub F₂ h₂)] at e
  have hπB : ∀ F ∈ (X.powersetCard k).image (idleSet S),
      idleSet S X \ F ∉ (X.powersetCard k).image (idleSet S) := by
    intro F hF hF'
    have h1 := hcardB _ hF'
    rw [card_sdiff_of_subset (hsub F hF), hcardB F hF, hcardX] at h1
    omega
  have hlog : ∀ F ∈ (X.powersetCard k).image (idleSet S),
      (dem (circHT S) (detectorsHTM S E W) (faultModelHT S)).IsLogical
      (F2.indicator F + F2.indicator (idleSet S X \ F)) := by
    intro F hF
    rw [F2.indicator_add_indicator disjoint_sdiff, union_sdiff_of_subset (hsub F hF),
      dem_circHT (S := S) E W]
    exact isLogical_idleSet B E hdet W hWz hXB ho
  have hlow := le_tvDist_mixedDecodedOutLaw_pairs _ _ _ dec _ d₀ 0 hdet' hw.nonneg
    hw.sum_eq_one ((X.powersetCard k).image (idleSet S)) (fun F => idleSet S X \ F)
    (fun F₁ h₁ F₂ h₂ h => hπ F₁ h₁ F₂ h₂ h) hπB hlog
  have hEq : ∑ Y ∈ X.powersetCard k, min (w (idleSet S Y)) (w (idleSet S (X \ Y))) =
      ∑ F ∈ (X.powersetCard k).image (idleSet S), min (w F) (w (idleSet S X \ F)) := by
    rw [sum_image fun a _ b _ h => idleSet_injective h]
    refine sum_congr rfl fun Y hY => ?_
    rw [idleSet, idleSet, idleSet, image_sdiff_of_injOn (idle_injective (S := S)).injOn
      (mem_powersetCard.1 hY).1]
  exact hEq.trans_le hlow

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
          tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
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
            tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec' d₀
                (vecMulVec (plusInput S.sh T)
                  (star (plusInput S.sh T))) w)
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
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_, fun dec' _ hXB _ ho _ hk _ _ hw =>
    tvRH_any_ge B hB E hdet W hWz hWX dec' d₀
      (hz (plusInput_mem (S := S.sh) (T := T) B hB)) hXB ho hk hw⟩
  have hlaw : cleanObsLaw (circHT S) (detectorsHTM S E W) (vecMulVec ψ (star ψ)) d₀ =
      xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ := by
    funext o
    rw [← sum_cleanDetObsProb_circHT ⊥ B hB hψ E W hWz hWX o, cleanObsLaw,
      Finset.sum_eq_single d₀ (fun d _ hd => hz hψ d o hd) (fun h => absurd (mem_univ _) h)]
  rw [← hlaw]
  refine qicCircuit_decoded_tv_le_random_of_ldpc (circHT S) (detectorsHTM S E W)
    (faultModelHT S) hmin.isClusterHalving ?_ (one_le_memDelta _ _ _) ?_ hN1 _ d₀
    (hz hψ) (isProbDist_cleanObsLaw (circHT S) measHermitian_circHT _ hnorm d₀ (hz hψ)) hw hp0 hp
  · rw [hdem]; exact degree_memDemTM_le hsub E hconst W hX hZ
  · rw [hdem]; exact hd

end TVExtraction

namespace TVChain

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
          tvDist (mixedDecodedOutLaw (circHT (chS d k))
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
          tvDist (mixedDecodedOutLaw (circHT (chS d k))
              (detectorsHTM (chS d k) (chE d k) (chW d k))
              (faultModelHT (chS d k)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d k) d) (3 * d))
                (star (plusInput (rectSched (chainR d k) d) (3 * d))))
              (depolWeight (rectSched (chainR d k) d) (3 * d) p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) (plusInput (rectSched (chainR d k) d) (3 * d)))) := by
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
  obtain ⟨d₀, hup, hlow⟩ := tvRH_threshold_optimal (patchZ d k) (patchZ_le_dual_bot d k)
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
