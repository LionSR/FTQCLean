/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.SharpChain
import FTQCLean.FT.CircuitTV.RoundsLower
import FTQCLean.FT.CircuitTV.ErrorSandwich

/-!
# The logical error of surface-code memory grows with the number of rounds

The lower bound with one block per round (`FT/CircuitTV/RoundsLower.lean`) for the `T`-round
memory of the distance-`d` rotated surface code, together with the sharp cluster bound.

## Main results

* `TVChain.memory_rounds`, `TVChain.memoryX_rounds`: the `T`-round surface-code memory in both
  bases, and `memory_rounds_linear`, `memoryX_rounds_linear`: the bound
  `(T + 1) a / (2 (1 + (T + 1) a))` with `a = C(d, k) (p/16)^k (1 - p)^k`.
* `TVChain.memory_theta`, `TVChain.memoryX_theta`: the decoded error of the `T`-round memory is
  `Θ((T + 1) p^⌈d/2⌉)`, both bounds explicit.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open MinWeightConverse FTQCLean.Semantics

namespace TVChain

/-! ### The surface-code memory -/

/-- The `Z`-checks of the memory commute with the logical `X` on the first column. -/
theorem hZ_dotProduct_patchCol {d T : ℕ} (r : Fin (T + 1))
    (b : Fin (rectSched (chainR d 0) d).nZ) :
    (memSch d T).hZ r b ⬝ᵥ F2.indicator (patchCol d 0) = 0 := by
  rw [indicator_patchCol, cut_hZ]
  split_ifs
  · exact zero_dotProduct _
  · obtain ⟨⟨r', c⟩, rfl⟩ := finProdFinEquiv.surjective b
    exact hZ_dotProduct_xcolLow r' c 0 (Or.inr (by simp [chainR]))

/-- The observables of the memory are the same words at every round. -/
theorem dReg_memWs {d T : ℕ} (o : Fin 0 ⊕ Fin 1) (r : Fin (T + 1)) :
    dReg (S := memSch d T) (memWs d T o) r.val = dReg (memWs d T o) 0 := by
  rcases o with j | j
  · exact j.elim0
  · simp only [memWs, chainW, dReg_obsRow]

/-- The logical observable of the memory anticommutes with the logical `X` on the first column. -/
theorem dReg_memWs_dotProduct_patchCol {d T : ℕ} (hd : 1 ≤ d) :
    dReg (S := memSch d T) (memWs d T (.inr 0)) 0 ⬝ᵥ F2.indicator (patchCol d 0) ≠ 0 :=
  chainW_dotProduct_patchCol (M := d) hd fun _ h1 h2 => absurd h2 (by omega)

/-- **The logical error of the surface-code memory grows with the number of rounds.** For the
`T`-round `Z`-basis memory of the distance-`d` rotated surface code under location-wise
depolarizing noise of strength `p ∈ [0, 1]`, there is one reference syndrome `d₀` for which the
minimum-weight decoder reaches, on every input of the patch and below threshold, the Born law up to
`|faults| / (e Δ) · (2 e Δ)^d p^⌈d/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`, and **no decoder** gets the
logical `|0⟩` input closer to its Born law than
`(1 - (1 - C(d, k) (p/16)^k (1 - p)^k)^(T+1)) / 2`, for every `k` with `d ≤ 2k ≤ 2d`. The lower
bound is at least `min(1, (T + 1) C(d, k) (p/16)^k (1 - p)^k) / 4`: the logical error per round
is bounded below independently of `T`. -/
theorem memory_rounds (d T : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) T → F2) → ℂ},
        ψ ∈ (patchCode d 0 T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circT (memSch d T))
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
      ∀ dec : Decoder (memDemTM (memSch d T) (memEs d T) (memWs d T)), ∀ {k : ℕ}, d ≤ 2 * k →
        k ≤ d →
        (1 - (1 - (d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) / 2 ≤
          statDist (mixedDecodedOutLaw (circT (memSch d T))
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
  have hw := isLocalStochastic_depolWeight (S := rectSched (chainR d 0) d) (T := T) hp0 hp1
  have hM : Windows 0 T (fun _ => 0) (fun _ => 0) d := fun _ h1 h2 => absurd h2 (by omega)
  have hW := chainW_detCond_bot hd hM
  have hdist := distGE_chainJoint hd hM
  rw [min_self] at hdist
  have e := dataZ_dReg_chainW (T := T) hd hM
  obtain ⟨d₀, hup, hlow⟩ := tvR_threshold_depol_rounds (patchZ d 0) (patchZ_le_dual_bot d 0)
    cut_isSub (memEs d T) cut_constAt detCond_patchZ _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le hd hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  rw [e] at hup hlow
  refine ⟨d₀, fun hψ hnorm hp => hup hψ hnorm hw hp0 hp, fun dec k hk hkd => ?_⟩
  have hcard : (patchCol d 0).card = d := card_patchCol d 0 hd
  have h := hlow dec hZ_dotProduct_patchCol dReg_memWs (dReg_memWs_dotProduct_patchCol hd)
    (k := k) (by rw [hcard]; omega) (by rw [hcard]; omega) hp0 hp1
  rwa [hcard] at h

/-- **The logical error per round of the surface-code memory.** With
`a = C(d, k) (p/16)^k (1 - p)^k`, no decoder gets the logical `|0⟩` input of the `T`-round memory
closer to its Born law than `(T + 1) a / (2 (1 + (T + 1) a))`, which is at least
`min(1, (T + 1) a) / 4`; minimum-weight decoding reaches the sharp cluster bound. -/
theorem memory_rounds_linear (d T : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) T → F2) → ℂ},
        ψ ∈ (patchCode d 0 T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circT (memSch d T))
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
      ∀ dec : Decoder (memDemTM (memSch d T) (memEs d T) (memWs d T)), ∀ {k : ℕ}, d ≤ 2 * k →
        k ≤ d →
        ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) /
            (2 * (1 + ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)))) ≤
          statDist (mixedDecodedOutLaw (circT (memSch d T))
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
  obtain ⟨d₀, hup, hlow⟩ := memory_rounds d T hd hp0 hp1
  exact ⟨d₀, hup, fun dec k hk hkd =>
    (frac_le_rounds_lower hk hp0 hp1 (T + 1)).trans (hlow dec hk hkd)⟩

/-- **The logical error of the surface-code `X`-memory grows with the number of rounds.** For the
`T`-round `X`-basis memory of the distance-`d` rotated surface code under location-wise
depolarizing noise of strength `p ∈ [0, 1]`, there is one reference syndrome `d₀` for which the
minimum-weight decoder reaches, on every input of the patch and below threshold, the Born law up to
`|faults| / (e Δ) · (2 e Δ)^d p^⌈d/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`, and **no decoder** gets the
logical `|+⟩` input closer to its Born law than
`(1 - (1 - C(d, k) (p/16)^k (1 - p)^k)^(T+1)) / 2`, for every `k` with `d ≤ 2k ≤ 2d`. The lower
bound is at least `min(1, (T + 1) C(d, k) (p/16)^k (1 - p)^k) / 4`: the logical error per round
is bounded below independently of `T`. -/
theorem memoryX_rounds (d T : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) T → F2) → ℂ},
        ψ ∈ (patchHCode d 0 T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circHT (memSch d T))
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
          (faultModelHT (memSch d T))), ∀ {k : ℕ}, d ≤ 2 * k → k ≤ d →
        (1 - (1 - (d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) / 2 ≤
          statDist (mixedDecodedOutLaw (circHT (memSch d T))
              (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelHT (memSch d T)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d 0) d) T)
                (star (plusInput (rectSched (chainR d 0) d) T)))
              (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) (plusInput (rectSched (chainR d 0) d) T))) := by
  have hw := isLocalStochastic_depolWeight (S := rectSched (chainR d 0) d) (T := T) hp0 hp1
  have hM : Windows 0 T (fun _ => 0) (fun _ => 0) d := fun _ h1 h2 => absurd h2 (by omega)
  have hW := chainW_detCond_bot hd hM
  have hdist := distGE_chainJoint hd hM
  rw [min_self] at hdist
  have e := dataZ_dReg_chainW (T := T) hd hM
  obtain ⟨d₀, hup, hlow⟩ := tvRH_threshold_depol_rounds (patchZ d 0) (patchZ_le_dual_bot d 0)
    cut_isSub (memEs d T) cut_constAt detCond_patchZ _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le hd hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  rw [e] at hup hlow
  refine ⟨d₀, fun hψ hnorm hp => hup hψ hnorm hw hp0 hp, fun dec k hk hkd => ?_⟩
  have hcard : (patchCol d 0).card = d := card_patchCol d 0 hd
  have h := hlow dec hZ_dotProduct_patchCol dReg_memWs (dReg_memWs_dotProduct_patchCol hd)
    (k := k) (by rw [hcard]; omega) (by rw [hcard]; omega) hp0 hp1
  rwa [hcard] at h

/-- **The logical error per round of the surface-code `X`-memory.** With
`a = C(d, k) (p/16)^k (1 - p)^k`, no decoder gets the logical `|+⟩` input of the `T`-round memory
closer to its Born law than `(T + 1) a / (2 (1 + (T + 1) a))`, which is at least
`min(1, (T + 1) a) / 4`; minimum-weight decoding reaches the sharp cluster bound. -/
theorem memoryX_rounds_linear (d T : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) T → F2) → ℂ},
        ψ ∈ (patchHCode d 0 T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circHT (memSch d T))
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
          (faultModelHT (memSch d T))), ∀ {k : ℕ}, d ≤ 2 * k → k ≤ d →
        ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) /
            (2 * (1 + ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)))) ≤
          statDist (mixedDecodedOutLaw (circHT (memSch d T))
              (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelHT (memSch d T)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d 0) d) T)
                (star (plusInput (rectSched (chainR d 0) d) T)))
              (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) (plusInput (rectSched (chainR d 0) d) T))) := by
  obtain ⟨d₀, hup, hlow⟩ := memoryX_rounds d T hd hp0 hp1
  exact ⟨d₀, hup, fun dec k hk hkd =>
    (frac_le_rounds_lower hk hp0 hp1 (T + 1)).trans (hlow dec hk hkd)⟩

/-- The number of fault mechanisms of the `T`-round memory of one patch is linear in `T`. -/
theorem card_mech_mem_le (d T : ℕ) :
    (Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
      (rectSched (chainR d 0) d).nZ 4 T) : ℝ) ≤ 140 * ((T : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 := by
  simpa using card_mech_chainT_le d 0 T

/-- **The decoded error of the surface-code memory is `Θ((T + 1) p^⌈d/2⌉)`.** For the `T`-round
`Z`-basis memory of the distance-`d` rotated surface code under location-wise depolarizing noise
of strength `p` below threshold, there is one reference syndrome `d₀` for which, on the logical
`|0⟩` input, no decoder is closer to the Born law than `(T + 1) a / (2 (1 + (T + 1) a))` with
`a = C(d, k) (p/16)^k (1 - p)^k` and `d ≤ 2k ≤ 2d`, while minimum-weight decoding is within
`140 (T + 1) (d + 1)^2 / (e Δ) · (2 e Δ)^d p^⌈d/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`. Taking
`k = ⌈d/2⌉`, both are linear in the number of rounds and of order `p^⌈d/2⌉`. -/
theorem memory_theta (d T : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ dec : Decoder (memDemTM (memSch d T) (memEs d T) (memWs d T)), ∀ {k : ℕ}, d ≤ 2 * k →
        k ≤ d →
        ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) /
            (2 * (1 + ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)))) ≤
          statDist (mixedDecodedOutLaw (circT (memSch d T))
              (detectorsTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelT (memSch d T)) dec d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d 0) d) (T := T) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))
                (star (zeroInput (S := rectSched (chainR d 0) d) (T := T) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))))
              (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) (zeroInput (S := rectSched (chainR d 0) d) (T := T)
                (patchZ d 0) (patchZ_le_dual_bot d 0))))) ∧
      statDist (mixedDecodedOutLaw (circT (memSch d T))
          (detectorsTM (memSch d T) (memEs d T) (memWs d T))
          (faultModelT (memSch d T))
          (memDemTM (memSch d T) (memEs d T) (memWs d T)).minWeightDecoder d₀
          (vecMulVec (zeroInput (S := rectSched (chainR d 0) d) (T := T) (patchZ d 0)
              (patchZ_le_dual_bot d 0))
            (star (zeroInput (S := rectSched (chainR d 0) d) (T := T) (patchZ d 0)
              (patchZ_le_dual_bot d 0))))
          (depolWeight (rectSched (chainR d 0) d) T p))
        (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
          (chainLog d 0 o)) (zeroInput (S := rectSched (chainR d 0) d) (T := T)
            (patchZ d 0) (patchZ_le_dual_bot d 0)))) ≤
        140 * ((T : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 / (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ ((d + 1) / 2) *
            (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
          (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  have hp1 : p ≤ 1 := hp.le.trans RotatedMemory.threshold_le_one
  have h1r := one_sub_two_e_delta_sqrt_pos hp0 hp
  have hΔ : (0 : ℝ) < memDelta 4 4 4 := by rw [SurfaceMemory.memDelta_four]; norm_num
  obtain ⟨d₀, hup, hlow⟩ := memory_rounds_linear d T hd hp0 hp1
  refine ⟨d₀, hlow, ?_⟩
  refine (hup (zeroInput_mem (S := rectSched (chainR d 0) d) (T := T) _ _)
    (zeroInput_norm _ _) hp).trans ?_
  gcongr
  exact card_mech_mem_le d T

/-- **The decoded error of the surface-code `X`-memory is `Θ((T + 1) p^⌈d/2⌉)`.** For the `T`-round
`X`-basis memory of the distance-`d` rotated surface code under location-wise depolarizing noise
of strength `p` below threshold, there is one reference syndrome `d₀` for which, on the logical
`|+⟩` input, no decoder is closer to the Born law than `(T + 1) a / (2 (1 + (T + 1) a))` with
`a = C(d, k) (p/16)^k (1 - p)^k` and `d ≤ 2k ≤ 2d`, while minimum-weight decoding is within
`140 (T + 1) (d + 1)^2 / (e Δ) · (2 e Δ)^d p^⌈d/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`. Taking
`k = ⌈d/2⌉`, both are linear in the number of rounds and of order `p^⌈d/2⌉`. -/
theorem memoryX_theta (d T : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ dec : Decoder (dem (circHT (memSch d T))
          (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
          (faultModelHT (memSch d T))), ∀ {k : ℕ}, d ≤ 2 * k → k ≤ d →
        ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) /
            (2 * (1 + ((T + 1 : ℕ) : ℝ) * ((d.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)))) ≤
          statDist (mixedDecodedOutLaw (circHT (memSch d T))
              (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
              (faultModelHT (memSch d T)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d 0) d) T)
                (star (plusInput (rectSched (chainR d 0) d) T)))
              (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) (plusInput (rectSched (chainR d 0) d) T)))) ∧
      statDist (mixedDecodedOutLaw (circHT (memSch d T))
          (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
          (faultModelHT (memSch d T))
          (dem (circHT (memSch d T))
            (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
            (faultModelHT (memSch d T))).minWeightDecoder d₀
          (vecMulVec (plusInput (rectSched (chainR d 0) d) T)
            (star (plusInput (rectSched (chainR d 0) d) T)))
          (depolWeight (rectSched (chainR d 0) d) T p))
        (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
          (chainLog d 0 o)) (plusInput (rectSched (chainR d 0) d) T))) ≤
        140 * ((T : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 / (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ ((d + 1) / 2) *
            (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
          (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  have hp1 : p ≤ 1 := hp.le.trans RotatedMemory.threshold_le_one
  have h1r := one_sub_two_e_delta_sqrt_pos hp0 hp
  have hΔ : (0 : ℝ) < memDelta 4 4 4 := by rw [SurfaceMemory.memDelta_four]; norm_num
  obtain ⟨d₀, hup, hlow⟩ := memoryX_rounds_linear d T hd hp0 hp1
  refine ⟨d₀, hlow, ?_⟩
  refine (hup (plusInput_mem (S := rectSched (chainR d 0) d) (T := T) _ _)
    plusInput_norm hp).trans ?_
  gcongr
  exact card_mech_mem_le d T

end TVChain
