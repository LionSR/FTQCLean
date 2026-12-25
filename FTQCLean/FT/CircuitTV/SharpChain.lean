/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.SharpLogical

/-!
# The exact error exponent of lattice surgery

With the sharp cluster bound (`ComposableFT.qicCircuit_decoded_tv_le_random_ceil`) the decoded
error of minimum-weight decoding is `O(p^((m+1)/2))` with `m = min(d, M)` the circuit distance,
for the chain surgery of `k + 1` distance-`d` patches with merge windows of at least `M` rounds.
The lower bounds for every decoder have exponent `d/2 + 1` (spacelike) and `L/2 + 1` (timelike,
window of length `L`). For odd `m` these agree: the decoded error is `Θ(p^((m+1)/2))`, with
constants independent of `p`, for minimum-weight decoding, and no decoder does better.

## Main results

* `TVChain.chain_window_sharp`, `TVChain.chainX_window_sharp`: the sharp cluster bound and the
  timelike and spacelike lower bounds for chain surgery with arbitrary merge windows.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open MinWeightConverse FTQCLean.Semantics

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
      (∀ dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
          (chainW d k T m0 m1)),
        (((m1 (j.val + 1) + 1 - m0 (j.val + 1)).choose
            ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1) : ℕ) : ℝ) *
          ((p / 16) ^ ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1) *
            (1 - p) ^ ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1)) ≤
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
                (patchZ d k) (patchZ_le_dual_bot d k))))) ∧
      ∀ dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
          (chainW d k T m0 m1)),
        ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) * (1 - p) ^ (d / 2 + 1)) ≤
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
  obtain ⟨d₀, hup, hlow⟩ := tvR_threshold_depol_logical_ceil (patchZ d k) (patchZ_le_dual_bot d k)
    cut_isSub (chainE d k T m0 m1) cut_constAt detCond_patchZ _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le (le_min hd hM1) hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  rw [e] at hup hlow
  refine ⟨d₀, fun hψ hnorm hp => hup hψ hnorm hw hp0 hp, fun dec => ?_, fun dec => ?_⟩
  · have hwin := hM (j.val + 1) (by omega) (by omega)
    obtain ⟨G, hG, hlog, hcard⟩ := exists_timelike_logical hd hM j hj0 hj1
    have h := hlow dec hG hlog (k := (m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1)
      (by rw [hcard]; omega) (by rw [hcard]; omega) hp0 hp1
    rwa [hcard] at h
  · obtain ⟨G, hG, hlog, hcard⟩ := exists_spacelike_logical (T := T) hd hM
    have h := hlow dec hG hlog (k := d / 2 + 1) (by rw [hcard]; omega) (by rw [hcard]; omega)
      hp0 hp1
    rwa [hcard] at h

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
      (∀ dec : Decoder (dem (circHT (chainSched d k T m0 m1))
          (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
          (faultModelHT (chainSched d k T m0 m1))),
        (((m1 (j.val + 1) + 1 - m0 (j.val + 1)).choose
            ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1) : ℕ) : ℝ) *
          ((p / 16) ^ ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1) *
            (1 - p) ^ ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1)) ≤
          statDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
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
  obtain ⟨d₀, hup, hlow⟩ := tvRH_threshold_depol_logical_ceil (patchZ d k) (patchZ_le_dual_bot d k)
    cut_isSub (chainE d k T m0 m1) cut_constAt detCond_patchZ _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le (le_min hd hM1) hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  rw [e] at hup hlow
  refine ⟨d₀, fun hψ hnorm hp => hup hψ hnorm hw hp0 hp, fun dec => ?_, fun dec => ?_⟩
  · have hwin := hM (j.val + 1) (by omega) (by omega)
    obtain ⟨G, hG, hlog, hcard⟩ := exists_timelike_logical hd hM j hj0 hj1
    have h := hlow dec hG hlog (k := (m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1)
      (by rw [hcard]; omega) (by rw [hcard]; omega) hp0 hp1
    rwa [hcard] at h
  · obtain ⟨G, hG, hlog, hcard⟩ := exists_spacelike_logical (T := T) hd hM
    have h := hlow dec hG hlog (k := d / 2 + 1) (by rw [hcard]; omega) (by rw [hcard]; omega)
      hp0 hp1
    rwa [hcard] at h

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
        ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) * (1 - p) ^ (d / 2 + 1)) ≤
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
  obtain ⟨d₀, hup, hlow⟩ := tvR_threshold_depol_logical_ceil (patchZ d k) (patchZ_le_dual_bot d k)
    cut_isSub (chainE d k T m0 m1) cut_constAt detCond_patchZ _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le (le_min hd hM1) hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  rw [e] at hup hlow
  refine ⟨d₀, fun hψ hnorm hp => hup hψ hnorm hw hp0 hp, fun dec => ?_⟩
  obtain ⟨G, hG, hlog, hcard⟩ := exists_spacelike_logical (T := T) hd hM
  have h := hlow dec hG hlog (k := d / 2 + 1) (by rw [hcard]; omega) (by rw [hcard]; omega)
    hp0 hp1
  rwa [hcard] at h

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
        ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) * (1 - p) ^ (d / 2 + 1)) ≤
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
  obtain ⟨d₀, hup, hlow⟩ := tvRH_threshold_depol_logical_ceil (patchZ d k) (patchZ_le_dual_bot d k)
    cut_isSub (chainE d k T m0 m1) cut_constAt detCond_patchZ _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le (le_min hd hM1) hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  rw [e] at hup hlow
  refine ⟨d₀, fun hψ hnorm hp => hup hψ hnorm hw hp0 hp, fun dec => ?_⟩
  obtain ⟨G, hG, hlog, hcard⟩ := exists_spacelike_logical (T := T) hd hM
  have h := hlow dec hG hlog (k := d / 2 + 1) (by rw [hcard]; omega) (by rw [hcard]; omega)
    hp0 hp1
  rwa [hcard] at h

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
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ ((d + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
          (chainW d k T m0 m1)),
        ((d.choose ((d + 1) / 2) : ℕ) : ℝ) * ((p / 16) ^ ((d + 1) / 2) * (1 - p) ^ ((d + 1) / 2)) ≤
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
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ M * p ^ ((M + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
          (chainW d k T m0 m1)),
        ((M.choose
            ((M + 1) / 2) : ℕ) : ℝ) *
          ((p / 16) ^ ((M + 1) / 2) *
            (1 - p) ^ ((M + 1) / 2)) ≤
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
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ d * p ^ ((d + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (dem (circHT (chainSched d k T m0 m1))
          (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
          (faultModelHT (chainSched d k T m0 m1))),
        ((d.choose ((d + 1) / 2) : ℕ) : ℝ) * ((p / 16) ^ ((d + 1) / 2) * (1 - p) ^ ((d + 1) / 2)) ≤
          statDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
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
          statDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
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
        ((d.choose ((d + 1) / 2) : ℕ) : ℝ) * ((p / 16) ^ ((d + 1) / 2) * (1 - p) ^ ((d + 1) / 2)) ≤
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
        ((d.choose ((d + 1) / 2) : ℕ) : ℝ) * ((p / 16) ^ ((d + 1) / 2) * (1 - p) ^ ((d + 1) / 2)) ≤
          statDist (mixedDecodedOutLaw (circHT (memSch d T))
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
