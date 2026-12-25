/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.SharpChain

/-!
# The exact error exponent at even distance

For even `d` the sharp cluster bound is `O(p^(d/2))` (`(d+1)/2 = d/2`), and the tie lower bound
(`MinWeightConverse.le_tvDist_mixedDecodedOutLaw_exclusive_tie`) applied to the `d` idle faults
on one column gives `C(d, d/2) (p/16)^(d/2) (1 - p)^(d/2) / 2` for every decoder. Together with
`FT/CircuitTV/SharpChain.lean` the decoded error of the surface-code memory and of lattice surgery
with windows of at least `d` rounds is `Θ(p^⌈d/2⌉)` for every distance `d`.

## Main results

* `TVChain.chain_window_spacelike_even`, `TVChain.chainX_window_spacelike_even`: the sharp
  spacelike sandwich at even distance.
* `TVChain.chain_exact_exponent_even`, `TVChain.memory_exact_exponent_even` and their `X` duals:
  the exact exponent `d/2` at even distance.
* `TVChain.memory_exact_exponent_ceil`, `TVChain.memoryX_exact_exponent_ceil`: **the decoded error
  of the surface-code memory is `Θ(p^⌈d/2⌉)` for every distance**.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open MinWeightConverse FTQCLean.Semantics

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
          statDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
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
          statDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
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
  have hW := chainW_detCond_bot hd hM
  have hdist := distGE_chainJoint hd hM
  have e := dataZ_dReg_chainW (T := T) hd hM
  obtain ⟨d₀, hup, hlow⟩ := tvR_threshold_depol_logical_tie (patchZ d k) (patchZ_le_dual_bot d k)
    cut_isSub (chainE d k T m0 m1) cut_constAt detCond_patchZ _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le (le_min hd hM1) hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  rw [e] at hup hlow
  refine ⟨d₀, fun hψ hnorm hp => hup hψ hnorm hw hp0 hp, fun dec => ?_⟩
  obtain ⟨G, hG, hlog, hcard⟩ := exists_spacelike_logical (T := T) hd hM
  have h := hlow dec hG hlog (k := d / 2) (by rw [hcard]; omega) hp0 hp1
  rwa [hcard] at h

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
          statDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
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
          statDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelHT (chainSched d k T m0 m1)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d k) d) T)
                (star (plusInput (rectSched (chainR d k) d) T)))
              (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) (plusInput (rectSched (chainR d k) d) T))) := by
  have hw := isLocalStochastic_depolWeight (S := rectSched (chainR d k) d) (T := T) hp0 hp1
  have hW := chainW_detCond_bot hd hM
  have hdist := distGE_chainJoint hd hM
  have e := dataZ_dReg_chainW (T := T) hd hM
  obtain ⟨d₀, hup, hlow⟩ := tvRH_threshold_depol_logical_tie (patchZ d k) (patchZ_le_dual_bot d k)
    cut_isSub (chainE d k T m0 m1) cut_constAt detCond_patchZ _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le (le_min hd hM1) hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  rw [e] at hup hlow
  refine ⟨d₀, fun hψ hnorm hp => hup hψ hnorm hw hp0 hp, fun dec => ?_⟩
  obtain ⟨G, hG, hlog, hcard⟩ := exists_spacelike_logical (T := T) hd hM
  have h := hlow dec hG hlog (k := d / 2) (by rw [hcard]; omega) hp0 hp1
  rwa [hcard] at h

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
          statDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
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
          statDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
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
          statDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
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
          statDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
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
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ (d / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (memDemTM (memSch d T) (memEs d T) (memWs d T)),
        ((d.choose (d / 2) : ℕ) : ℝ) * ((p / 16) ^ (d / 2) * (1 - p) ^ (d / 2)) / 2 ≤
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
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ (d / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (dem (circHT (memSch d T))
          (detectorsHTM (memSch d T) (memEs d T) (memWs d T))
          (faultModelHT (memSch d T))),
        ((d.choose (d / 2) : ℕ) : ℝ) * ((p / 16) ^ (d / 2) * (1 - p) ^ (d / 2)) / 2 ≤
          statDist (mixedDecodedOutLaw (circHT (memSch d T))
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
      ∀ dec : Decoder (memDemTM (memSch d T) (memEs d T) (memWs d T)),
        ((d.choose ((d + 1) / 2) : ℕ) : ℝ) * ((p / 16) ^ ((d + 1) / 2) * (1 - p) ^ ((d + 1) / 2)) /
          2 ≤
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
  rcases Nat.mod_two_eq_zero_or_one d with he | ho
  · rw [show (d + 1) / 2 = d / 2 by omega]
    exact memory_exact_exponent_even d T hd he hp0 hp1
  · obtain ⟨d₀, h1, h2⟩ := memory_exact_exponent d T hd ho hp0 hp1
    exact ⟨d₀, h1, fun dec => (half_choose_mul_le _ _ hp0 hp1).trans (h2 dec)⟩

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
          (faultModelHT (memSch d T))),
        ((d.choose ((d + 1) / 2) : ℕ) : ℝ) * ((p / 16) ^ ((d + 1) / 2) * (1 - p) ^ ((d + 1) / 2)) /
          2 ≤
          statDist (mixedDecodedOutLaw (circHT (memSch d T))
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
    exact ⟨d₀, h1, fun dec => (half_choose_mul_le _ _ hp0 hp1).trans (h2 dec)⟩

end TVChain
