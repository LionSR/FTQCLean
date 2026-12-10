/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.MemoryConverse
import FTQCLean.FT.MinWeightUnion

/-!
# The exact order of the decoded error of surface-code memory

For odd distance `d`, minimum-weight decoding of the rotated surface-code memory fails with
probability of exact order `p^((d+1)/2)` as `p → 0`:
* on every input, the decoded law is the Born law of logical `Z` up to
  `C(|faults|, (d+1)/2) p^((d+1)/2)`, for every local stochastic noise of rate `p`, with no
  threshold condition (the union bound, `FT/MinWeightUnion.lean`);
* on the logical `|0⟩` input under depolarizing noise, it is at least
  `C(d, (d+1)/2) (p/16)^((d+1)/2) (1 - p)^L` away from it (the converse,
  `FT/CircuitTV/MemoryConverse.lean`).

## Main results

* `TVExtraction.tvR_born_union_two_sided`: the union upper bound and the converse lower bound
  with one reference syndrome, for the time-varying extraction circuits.
* `TVChain.memoryR_order_depol`: **the exact order `p^((d+1)/2)` of the decoded error of the
  distance-`d` surface-code memory**.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open FTQCLean.Semantics

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]
variable {O : Type} [Fintype O] [DecidableEq O]

/-- **The two-sided union bound.** For the minimum-weight decoder there is one reference
syndrome `d₀` for which both of the following hold.
* Upper bound: on every input of the patch code, for every local stochastic noise of rate `p`,
  the decoded law is the Born law up to `C(|faults|, ⌈N/2⌉) p^⌈N/2⌉`.
* Lower bound: on the logical `|0⟩` input, the decoded law is, away from the Born law, at least
  the noise weight of the idle `X` fault paths covering more than half of any logical `X`. -/
theorem tvR_born_union_two_sided (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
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
      ∀ {X : Finset V}, F2.indicator X ∈ B.dual → ∀ {o₁ : O},
        dReg (W o₁) 0 ⬝ᵥ F2.indicator X ≠ 0 →
        ∀ {w : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ}
          {q : Mech V S.sh.nX S.sh.nZ S.sh.W T → ℝ}, IsLocalStochastic w q →
          ∑ Y ∈ X.powerset with 2 * (X \ Y).card < N, w (idleSet S Y) ≤
            tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
                (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
                  (star (zeroInput (S := S.sh) (T := T) B hB))) w)
              (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (zeroInput (S := S.sh) (T := T) B hB))) := by
  obtain ⟨d₀, hz⟩ := FlatCircuit.cleanDetObsProb_eq_zero_of_isDeterministic (O := O)
    (circT S) measHermitian_circT (detectorsTM S E W) (stateCodeB (S := S.sh) (T := T) ⊥ B hB)
    (detectorsTM_isDeterministic_B ⊥ B hB E W hdet)
    (fun d => isCommutingCheck_of_zSupp (zSupp_detRowE E d))
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 => ?_, fun hXB _ ho _ _ hw =>
    tvR_born_ge B hB E hdet W hWz hWX hd hmin d₀
      (hz (zeroInput_mem (S := S.sh) (T := T) B hB)) hXB ho hw⟩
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

/-- Depolarizing noise puts weight at least `C(d, ⌊d/2⌋ + 1) (p/16)^(⌊d/2⌋+1) (1 - p)^L` on the
idle fault paths covering more than half of the first column. -/
theorem le_sum_depolWeight_memCol (d : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) *
        (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
          Loc (RQ (chainR d 0) d) (rectSched (chainR d 0) d))) ≤
      ∑ Y ∈ (memCol d).powerset with 2 * (memCol d \ Y).card < d,
        depolWeight (rectSched (chainR d 0) d) (3 * d) p (idleSet (memS d) Y) := by
  have hw := isLocalStochastic_depolWeight (S := rectSched (chainR d 0) d) (T := 3 * d) hp0 hp1
  have hsub : (memCol d).powersetCard (d / 2 + 1) ⊆
      (memCol d).powerset.filter fun Y => 2 * (memCol d \ Y).card < d := by
    intro Y hY
    obtain ⟨hYX, hYc⟩ := mem_powersetCard.1 hY
    refine mem_filter.2 ⟨mem_powerset.2 hYX, ?_⟩
    rw [card_sdiff_of_subset hYX, card_memCol d hd, hYc]
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun Y _ _ => hw.nonneg _)
  calc ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) *
        (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
          Loc (RQ (chainR d 0) d) (rectSched (chainR d 0) d))) =
      ∑ Y ∈ (memCol d).powersetCard (d / 2 + 1), (p / 16) ^ Y.card *
        (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
          Loc (RQ (chainR d 0) d) (rectSched (chainR d 0) d)) := by
        rw [sum_congr rfl fun Y hY => by rw [(mem_powersetCard.1 hY).2], sum_const,
          card_powersetCard, card_memCol d hd, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun Y _ => le_depolWeight_idleSet (S := memS d) hp0 hp1 Y

/-- **The exact order of the decoded error of surface-code memory.** For odd distance `d`, there
is one reference syndrome `d₀` for which the minimum-weight decoded `3d`-round memory of the
distance-`d` rotated surface code satisfies:
* on every input `ψ` of the patch and under every local stochastic noise of rate `p ≥ 0`, the
  decoded law is the Born law of logical `Z` up to `C(|faults|, (d+1)/2) p^((d+1)/2)`;
* on the logical `|0⟩` input under depolarizing noise of strength `p ∈ [0, 1]`, it is at least
  `C(d, (d+1)/2) (p/16)^((d+1)/2) (1 - p)^L` away from the Born law (`L` the number of
  locations).
So for fixed `d` the decoded error is of exact order `p^((d+1)/2)` as `p → 0`. -/
theorem memoryR_order_depol (d : ℕ) (hd : 1 ≤ d) (hodd : d % 2 = 1) :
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
      ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
        ((d.choose ((d + 1) / 2) : ℕ) : ℝ) * ((p / 16) ^ ((d + 1) / 2) *
            (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
              Loc (RQ (chainR d 0) d) (rectSched (chainR d 0) d))) ≤
          tvDist (mixedDecodedOutLaw (circT (memS d)) (detectorsTM (memS d) (memE d) (memW d))
              (faultModelT (memS d)) (memDemTM (memS d) (memE d) (memW d)).minWeightDecoder d₀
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
  obtain ⟨d₀, hup, hlow⟩ := tvR_born_union_two_sided (S := memS d) (patchZ d 0)
    (patchZ_le_dual_bot d 0)
    (memE d)
    (cut_detCond (patchZ d 0).dual fun b hb _ => by
      rw [LinearCode.dual_dual]; exact Submodule.subset_span ⟨b, hb, rfl⟩) _
    (fun o => (hW o).1) (fun o => (hW o).2.2) hd hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm {w p} hw hp0 => ?_, fun {p} hp0 hp1 => ?_⟩
  · have h := hup hψ hnorm hw hp0
    rwa [e] at h
  · have ho : dReg (S := memS d) (memW d (.inr 0)) 0 ⬝ᵥ F2.indicator (memCol d) ≠ 0 := by
      rw [indicator_memCol, dReg_chainW_zero hd hM]
      simp only [chainLog, Fin.val_zero, zero_mul]
      rw [zrow_dotProduct_xcol (by simp [chainR]; omega) (by omega)]
      exact one_ne_zero
    have h := hlow (X := memCol d) (by rw [indicator_memCol]; exact xcol_mem_dual_patchZ d 0 0)
      ho (isLocalStochastic_depolWeight (S := rectSched (chainR d 0) d) (T := 3 * d) hp0 hp1)
    rw [e] at h
    have hk : d / 2 + 1 = (d + 1) / 2 := by omega
    have key := le_sum_depolWeight_memCol d hd hp0 hp1
    rw [hk] at key
    exact key.trans h

end TVChain
