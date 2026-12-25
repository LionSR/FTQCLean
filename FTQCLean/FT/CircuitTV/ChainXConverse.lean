/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.ChainConverse
import FTQCLean.FT.CircuitTV.ConverseH
import FTQCLean.FT.CircuitTV.ChainXBorn

/-!
# The two-sided threshold bound for `X`-type lattice surgery

The `X`-type chain surgery (the Hadamard dual of `FT/CircuitTV/Chain.lean`) satisfies the
two-sided bound of `FT/CircuitTV/ChainConverse.lean`, with the logical `|+⟩` input in place of the
logical `|0⟩` input. The case `k = 0` is the `X`-basis surface-code memory.

## Main results

* `TVChain.chainXR_born_two_sided`: **the two-sided threshold bound for `X`-type chain surgery**.
* `TVChain.chainXR_two_sided_depol`: the two-sided bound under depolarizing noise.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open FTQCLean.Semantics

namespace TVChain

/-- The detector error model of the dual chain with the standard windows. -/
noncomputable abbrev chDemH (d k : ℕ) :=
  dem (circHT (chS d k)) (detectorsHTM (chS d k) (chE d k) (chW d k)) (faultModelHT (chS d k))

/-- **The two-sided threshold bound for `X`-type chain lattice surgery.** For the `X`-type chain
surgery of `k + 1` distance-`d` patches with minimum-weight decoding there is a reference
syndrome `d₀` such that:
* on every input `ψ` of the patches, the decoded law is the Born law of `X_j ⊗ X_{j+1}` and
  `X_j` up to `|faults| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`, for every local stochastic
  noise of strength `p` below threshold;
* on the logical `|+⟩` input, for every local stochastic noise `w`, the decoded law is at least
  `∑ w(idle faults on Y)` away from the Born law, the sum over the subsets `Y` of the first
  column of the first patch with `2 |column \ Y| < d`. -/
theorem chainXR_born_two_sided (d k : ℕ) (hd : 1 ≤ d) :
    ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (3 * d) → F2) → ℂ},
        ψ ∈ (patchHCode d k (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
            (rectSched (chainR d k) d).nZ 4 (3 * d)) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT (chS d k)) (detectorsHTM (chS d k) (chE d k) (chW d k))
              (faultModelHT (chS d k)) (chDemH d k).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) w)
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 (3 * d)) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ {w : Finset (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
          (rectSched (chainR d k) d).nZ 4 (3 * d)) → ℝ}
        {q : Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
          (rectSched (chainR d k) d).nZ 4 (3 * d) → ℝ},
        IsLocalStochastic w q →
        ∑ Y ∈ (patchCol d k).powerset with 2 * (patchCol d k \ Y).card < d,
            w (idleSet (chS d k) Y) ≤
          tvDist (mixedDecodedOutLaw (circHT (chS d k)) (detectorsHTM (chS d k) (chE d k) (chW d k))
              (faultModelHT (chS d k)) (chDemH d k).minWeightDecoder d₀
              (vecMulVec (plusInput (rectSched (chainR d k) d) (3 * d))
                (star (plusInput (rectSched (chainR d k) d) (3 * d)))) w)
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) (plusInput (rectSched (chainR d k) d) (3 * d)))) := by
  have hM := windows_ghz d k
  have hW := chainW_detCond hd hM ⊥ (fun _ _ _ => mem_dual_bot_chain _)
    (fun _ _ => mem_dual_bot_chain _)
  have hdist : (memDemTM (chS d k) (chE d k) (chW d k)).DistGE d := by
    have h := distGE_chainJoint hd hM
    rwa [show min d (d + 1) = d by omega] at h
  have e : (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
      (dReg (S := chS d k) (chW d k o) 0)) = fun o => dataZ (chainLog d k o) :=
    funext fun o => by rw [dReg_chainW_zero hd hM]
  obtain ⟨d₀, hup, hlow⟩ := tvRH_born_two_sided (patchZ d k) (patchZ_le_dual_bot d k) cut_isSub
    (chE d k) cut_constAt
    (cut_detCond (patchZ d k).dual fun b hb _ => by
      rw [LinearCode.dual_dual]; exact Submodule.subset_span ⟨b, hb, rfl⟩) _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le hd hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm {w p} hw hp0 hp => ?_, fun {w q} hw => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    rwa [e] at h
  · have ho : dReg (S := chS d k) (chW d k (.inr 0)) 0 ⬝ᵥ F2.indicator (patchCol d k) ≠ 0 := by
      rw [indicator_patchCol, dReg_chainW_zero hd hM]
      simp only [chainLog, Fin.val_zero, zero_mul]
      rw [zrow_dotProduct_xcolLow (by change 0 < k * (d + 1) + d; omega) (by omega) (by omega)]
      exact one_ne_zero
    have h := hlow (X := patchCol d k)
      (by rw [indicator_patchCol]; exact xcolLow_mem_dual_patchZ d k) ho hw
    rwa [e] at h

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
          tvDist (mixedDecodedOutLaw (circHT (chS d k)) (detectorsHTM (chS d k) (chE d k) (chW d k))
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
        tvDist (mixedDecodedOutLaw (circHT (chS d k)) (detectorsHTM (chS d k) (chE d k) (chW d k))
            (faultModelHT (chS d k)) (chDemH d k).minWeightDecoder d₀
            (vecMulVec (plusInput (rectSched (chainR d k) d) (3 * d))
              (star (plusInput (rectSched (chainR d k) d) (3 * d))))
            (depolWeight (rectSched (chainR d k) d) (3 * d) p))
          (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
            (chainLog d k o)) (plusInput (rectSched (chainR d k) d) (3 * d)))) := by
  have hw := isLocalStochastic_depolWeight (S := rectSched (chainR d k) d) (T := 3 * d) hp0 hp1
  obtain ⟨d₀, hup, hlow⟩ := chainXR_born_two_sided d k hd
  refine ⟨d₀, fun hψ hnorm hp => hup hψ hnorm hw hp0 hp, le_trans ?_ (hlow hw)⟩
  have hsub : (patchCol d k).powersetCard (d / 2 + 1) ⊆
      (patchCol d k).powerset.filter fun Y => 2 * (patchCol d k \ Y).card < d := by
    intro Y hY
    obtain ⟨hYX, hYc⟩ := mem_powersetCard.1 hY
    refine mem_filter.2 ⟨mem_powerset.2 hYX, ?_⟩
    rw [card_sdiff_of_subset hYX, card_patchCol d k hd, hYc]
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun Y _ _ => hw.nonneg _)
  calc ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) *
        (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
          Loc (RQ (chainR d k) d) (rectSched (chainR d k) d))) =
      ∑ Y ∈ (patchCol d k).powersetCard (d / 2 + 1), (p / 16) ^ Y.card *
        (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
          Loc (RQ (chainR d k) d) (rectSched (chainR d k) d)) := by
        rw [sum_congr rfl fun Y hY => by rw [(mem_powersetCard.1 hY).2], sum_const,
          card_powersetCard, card_patchCol d k hd, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun Y _ => le_depolWeight_idleSet (S := chS d k) hp0 hp1 Y

end TVChain
