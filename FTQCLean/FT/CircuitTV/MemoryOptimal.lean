/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.MemoryOrder
import FTQCLean.FT.DecoderLower

/-!
# Minimum-weight decoding of surface-code memory is order-optimal

The decoded error of the distance-`d` surface-code memory under depolarizing noise is at least of
order `p^((d+1)/2)` for every decoder. Split the weight-`d` logical `X` of the first column into
`Y` and its complement. Idle faults on `Y` and on the complement have the same syndrome but flip
the logical differently, so every decoder gets one of them wrong. For odd `d` the minimum-weight
decoder reaches this order (`FT/CircuitTV/MemoryOrder.lean`).

## Main results

* `TVExtraction.tvR_any_ge`: for every decoder, on the logical `|0⟩` input, the decoded law is at
  least `∑_Y min (w(idle Y), w(idle (X \ Y)))` away from the Born law.
* `TVChain.memoryR_optimal_depol`: **minimum-weight decoding of surface-code memory is
  order-optimal**: for odd `d`, it reaches `C(|faults|, (d+1)/2) p^((d+1)/2)` on every input,
  and no decoder does better than `C(d, (d+1)/2) (p/16)^((d+1)/2) (1 - p)^L` on the logical
  `|0⟩` input.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open MinWeightConverse FTQCLean.Semantics

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]
variable {O : Type} [Fintype O] [DecidableEq O]

/-- **The lower bound for every decoder on the logical `|0⟩` input.** Let `X` be a logical `X`
operator (orthogonal to `B`, odd overlap with an observable) and `|X| < 2k`. For every decoder,
every reference syndrome `d₀` of the logical `|0⟩` input and every noise distribution `w`, the
decoded law is, away from the Born law, at least the sum over the `k`-subsets `Y ⊆ X` of
`min (w (idle faults on Y)) (w (idle faults on X \ Y))`. -/
theorem tvR_any_ge (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) (dec : Decoder (memDemTM S E W))
    (d₀ : Fin (T + 2) × Fin S.sh.nZ → F2)
    (hz : ∀ d o, d ≠ d₀ → cleanDetObsProb (circT S) (detectorsTM S E W)
      (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
        (star (zeroInput (S := S.sh) (T := T) B hB))) (d, o) = 0)
    {X : Finset V} (hXB : F2.indicator X ∈ B.dual) {o₁ : O}
    (ho : dReg (W o₁) 0 ⬝ᵥ F2.indicator X ≠ 0) {k : ℕ} (hk : X.card < 2 * k)
    {w : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {q : Mech V S.sh.nX S.sh.nZ S.sh.W T → ℝ}
    (hw : IsLocalStochastic w q) :
    ∑ Y ∈ X.powersetCard k, min (w (idleSet S Y)) (w (idleSet S (X \ Y))) ≤
      tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
          (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
            (star (zeroInput (S := S.sh) (T := T) B hB))) w)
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
  have hlog : ∀ F ∈ (X.powersetCard k).image (idleSet S), (memDemTM S E W).IsLogical
      (F2.indicator F + F2.indicator (idleSet S X \ F)) := by
    intro F hF
    rw [F2.indicator_add_indicator disjoint_sdiff, union_sdiff_of_subset (hsub F hF)]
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

/-- **Order-optimality of minimum-weight decoding.** There is one reference syndrome `d₀` for
which both of the following hold.
* Upper bound: on every input of the patch code, for every local stochastic noise of rate `p`,
  the decoded law is the Born law up to `C(|faults|, ⌈N/2⌉) p^⌈N/2⌉`.
* Lower bound for every decoder: on the logical `|0⟩` input, the decoded law is, away from the
  Born law, at least `∑_Y min (w(idle Y), w(idle (X \ Y)))` over the `k`-subsets of any logical
  `X` with `|X| < 2k`. -/
theorem tvR_born_optimal (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0)
    {N : ℕ} (hN1 : 1 ≤ N) (hd : (memDemTM S E W).DistGE N)
    {dec : Decoder (memDemTM S E W)} (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2,
      (∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := S.sh) (T := T) ⊥ B hB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p →
          tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            ((Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T)).choose ((N + 1) / 2) : ℝ) *
              p ^ ((N + 1) / 2)) ∧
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
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 => ?_, fun dec' _ hXB _ ho _ hk _ _ hw =>
    tvR_any_ge B hB E hdet W hWz hWX dec' d₀
      (hz (zeroInput_mem (S := S.sh) (T := T) B hB)) hXB ho hk hw⟩
  have hlaw : cleanObsLaw (circT S) (detectorsTM S E W) (vecMulVec ψ (star ψ)) d₀ =
      zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ := by
    funext o
    rw [← sum_cleanDetObsProb_circT ⊥ B hB hψ E W hWz hWX o, cleanObsLaw,
      Finset.sum_eq_single d₀ (fun d _ hd => hz hψ d o hd) (fun h => absurd (mem_univ _) h)]
  rw [← hlaw]
  exact qicCircuit_decoded_tv_le_minWeight_union (circT S) (detectorsTM S E W) (faultModelT S)
    hmin hd hN1 _ d₀ (hz hψ)
    (isProbDist_cleanObsLaw (circT S) measHermitian_circT _ hnorm d₀ (hz hψ)) hw hp0
end TVExtraction

namespace TVChain

open TVExtraction

/-- For every split `Y` of the first column with `|Y| = d/2 + 1`, both halves carry depolarizing
weight at least `(p/16)^(d/2+1) (1 - p)^L`. Summed over the splits: `C(d, d/2+1)` copies. -/
theorem le_sum_min_depolWeight_memCol (d : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) *
        (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
          Loc (RQ (chainR d 0) d) (rectSched (chainR d 0) d))) ≤
      ∑ Y ∈ (memCol d).powersetCard (d / 2 + 1),
        min (depolWeight (rectSched (chainR d 0) d) (3 * d) p (idleSet (memS d) Y))
          (depolWeight (rectSched (chainR d 0) d) (3 * d) p (idleSet (memS d) (memCol d \ Y))) := by
  have hq0 : 0 ≤ p / 16 := by positivity
  have hq1 : p / 16 ≤ 1 := by linarith
  have h1p : 0 ≤ (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
      Loc (RQ (chainR d 0) d) (rectSched (chainR d 0) d)) := pow_nonneg (by linarith) _
  have hc : ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) *
      (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
        Loc (RQ (chainR d 0) d) (rectSched (chainR d 0) d))) =
      ∑ _Y ∈ (memCol d).powersetCard (d / 2 + 1), (p / 16) ^ (d / 2 + 1) *
        (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
          Loc (RQ (chainR d 0) d) (rectSched (chainR d 0) d)) := by
    rw [sum_const, card_powersetCard, card_memCol d hd, nsmul_eq_mul]
  rw [hc]
  refine sum_le_sum fun Y hY => le_min ?_ ?_
  · obtain ⟨_, hYc⟩ := mem_powersetCard.1 hY
    have h := le_depolWeight_idleSet (S := memS d) hp0 hp1 Y
    rwa [hYc] at h
  · obtain ⟨hYX, hYc⟩ := mem_powersetCard.1 hY
    have h := le_depolWeight_idleSet (S := memS d) hp0 hp1 (memCol d \ Y)
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 ?_) h1p) h
    rw [card_sdiff_of_subset hYX, hYc, card_memCol d hd]
    omega

/-- **Minimum-weight decoding of surface-code memory is order-optimal.** For odd distance `d`,
there is one reference syndrome `d₀` for the `3d`-round memory of the distance-`d` rotated surface
code such that:
* the minimum-weight decoder reaches the Born law of logical `Z` up to
  `C(|faults|, (d+1)/2) p^((d+1)/2)`, on every input and under every local stochastic noise of
  rate `p ≥ 0`;
* **no decoder** does better than `C(d, (d+1)/2) (p/16)^((d+1)/2) (1 - p)^L` on the logical `|0⟩`
  input under depolarizing noise of strength `p ∈ [0, 1]`.

So the decoded error of surface-code memory is of exact order `p^((d+1)/2)`, and the minimum-weight
decoder reaches it. -/
theorem memoryR_optimal_depol (d : ℕ) (hd : 1 ≤ d) (hodd : d % 2 = 1) :
    ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) (3 * d) → F2) → ℂ},
        ψ ∈ (patchCode d 0 (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
            (rectSched (chainR d 0) d).nZ 4 (3 * d)) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) → 0 ≤ p →
          tvDist (mixedDecodedOutLaw (circT (memS d)) (detectorsTM (memS d) (memE d) (memW d))
              (faultModelT (memS d)) (memDemTM (memS d) (memE d) (memW d)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) w)
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := 3 * d)
              (chainLog d 0 o)) ψ)) ≤
            ((Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
                (rectSched (chainR d 0) d).nZ 4 (3 * d))).choose ((d + 1) / 2) : ℝ) *
              p ^ ((d + 1) / 2)) ∧
      ∀ (dec : Decoder (memDemTM (memS d) (memE d) (memW d))) {p : ℝ}, 0 ≤ p → p ≤ 1 →
        ((d.choose ((d + 1) / 2) : ℕ) : ℝ) * ((p / 16) ^ ((d + 1) / 2) *
            (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
              Loc (RQ (chainR d 0) d) (rectSched (chainR d 0) d))) ≤
          tvDist (mixedDecodedOutLaw (circT (memS d)) (detectorsTM (memS d) (memE d) (memW d))
              (faultModelT (memS d)) dec d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d 0) d) (T := 3 * d) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))
                (star (zeroInput (S := rectSched (chainR d 0) d) (T := 3 * d) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))))
              (depolWeight (rectSched (chainR d 0) d) (3 * d) p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := 3 * d)
              (chainLog d 0 o)) (zeroInput (S := rectSched (chainR d 0) d) (T := 3 * d)
                (patchZ d 0) (patchZ_le_dual_bot d 0)))) := by
  have hM := windows_ghz d 0
  have hW := chainW_detCond hd hM ⊥ (fun _ _ _ => mem_dual_bot_chain _)
    (fun _ _ => mem_dual_bot_chain _)
  have hdist : (memDemTM (memS d) (memE d) (memW d)).DistGE d := by
    have h := distGE_chainJoint hd hM
    rwa [show min d (d + 1) = d by omega] at h
  have e : (fun o => dataZ (S := rectSched (chainR d 0) d) (T := 3 * d)
      (dReg (S := memS d) (memW d o) 0)) = fun o => dataZ (chainLog d 0 o) :=
    funext fun o => by rw [dReg_chainW_zero hd hM]
  obtain ⟨d₀, hup, hlow⟩ := tvR_born_optimal (S := memS d) (patchZ d 0)
    (patchZ_le_dual_bot d 0)
    (memE d)
    (cut_detCond (patchZ d 0).dual fun b hb _ => by
      rw [LinearCode.dual_dual]; exact Submodule.subset_span ⟨b, hb, rfl⟩) _
    (fun o => (hW o).1) (fun o => (hW o).2.2) hd hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm {w p} hw hp0 => ?_, fun dec {p} hp0 hp1 => ?_⟩
  · have h := hup hψ hnorm hw hp0
    rwa [e] at h
  · have ho : dReg (S := memS d) (memW d (.inr 0)) 0 ⬝ᵥ F2.indicator (memCol d) ≠ 0 := by
      rw [indicator_memCol, dReg_chainW_zero hd hM]
      simp only [chainLog, Fin.val_zero, zero_mul]
      rw [zrow_dotProduct_xcol (by simp [chainR]; omega) (by omega)]
      exact one_ne_zero
    have h := hlow dec (X := memCol d)
      (by rw [indicator_memCol]; exact xcol_mem_dual_patchZ d 0 0) ho
      (k := d / 2 + 1) (by rw [card_memCol d hd]; omega)
      (isLocalStochastic_depolWeight (S := rectSched (chainR d 0) d) (T := 3 * d) hp0 hp1)
    rw [e] at h
    have hk : d / 2 + 1 = (d + 1) / 2 := by omega
    have key := le_sum_min_depolWeight_memCol d hd hp0 hp1
    rw [hk] at key h
    exact key.trans h

end TVChain
