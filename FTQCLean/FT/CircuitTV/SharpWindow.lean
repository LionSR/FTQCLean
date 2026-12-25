/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.ExactExponent

/-!
# The exact error exponent of lattice surgery with merge windows

For the chain surgery of `k + 1` distance-`d` patches whose merge windows have at least `M`
rounds, one of them exactly `M`, the decoded error of minimum-weight decoding and the best decoded
error of any decoder are both `Θ(p^⌈m/2⌉)` with `m = min(d, M)`. When `M < d` the timelike logical
(readout errors of one seam check across the shortest window) sets the exponent; otherwise the
spacelike logical (idle faults on one column).

## Main results

* `TVChain.chain_window_timelike_even`, `TVChain.chainX_window_timelike_even`: the sharp timelike
  sandwich at even window length.
* `TVChain.chain_exact_exponent_window`, `TVChain.chainX_exact_exponent_window`: **the decoded
  error of lattice surgery is `Θ(p^⌈min(d, M)/2⌉)`**.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open MinWeightConverse FTQCLean.Semantics

namespace TVChain

/-- **The sharp timelike sandwich for chain surgery at even window length.** For the chain surgery
of `k + 1` distance-`d` rotated surface-code patches with merge windows of at least `M ≥ 1` rounds,
under location-wise depolarizing noise of strength `p ∈ [0, 1]`, let seam `j` be merged in the
rounds `m0, …, m1` with `1 ≤ m0`, `m1 < T` and `L = m1 + 1 - m0` even. There is one reference
syndrome `d₀` for which the minimum-weight decoder reaches the sharp cluster bound with
`m = min(d, M)` below threshold, and **no decoder** gets the logical `|0⟩` input closer to its Born
law than `C(L, L/2) (p/16)^(L/2) (1 - p)^(L/2) / 2`. -/
theorem chain_window_timelike_even (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (hM : Windows k T m0 m1 M) (hM1 : 1 ≤ M) (j : Fin k) (hj0 : 1 ≤ m0 (j.val + 1))
    (hj1 : m1 (j.val + 1) < T) (heven : (m1 (j.val + 1) + 1 - m0 (j.val + 1)) % 2 = 0) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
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
        (((m1 (j.val + 1) + 1 - m0 (j.val + 1)).choose
            ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2) : ℕ) : ℝ) *
          ((p / 16) ^ ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2) *
            (1 - p) ^ ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2)) / 2 ≤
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
  have hwin := hM (j.val + 1) (by omega) (by omega)
  obtain ⟨G, hG, hlog, hcard⟩ := exists_timelike_logical hd hM j hj0 hj1
  have h := hlow dec hG hlog (k := (m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2)
    (by rw [hcard]; omega) hp0 hp1
  rwa [hcard] at h

/-- **The sharp timelike sandwich for `X`-type chain surgery at even window length.** For the
`X`-type chain surgery of `k + 1` distance-`d` rotated surface-code patches with merge windows of at
least `M ≥ 1` rounds, under location-wise depolarizing noise of strength `p ∈ [0, 1]`, let seam `j`
be merged in the rounds `m0, …, m1` with `1 ≤ m0`, `m1 < T` and `L = m1 + 1 - m0` even. There is one
reference syndrome `d₀` for which the minimum-weight decoder reaches the sharp cluster bound with
`m = min(d, M)` below threshold, and **no decoder** gets the logical `|+⟩` input closer to its Born
law than `C(L, L/2) (p/16)^(L/2) (1 - p)^(L/2) / 2`. -/
theorem chainX_window_timelike_even (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (hM : Windows k T m0 m1 M) (hM1 : 1 ≤ M) (j : Fin k) (hj0 : 1 ≤ m0 (j.val + 1))
    (hj1 : m1 (j.val + 1) < T) (heven : (m1 (j.val + 1) + 1 - m0 (j.val + 1)) % 2 = 0) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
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
        (((m1 (j.val + 1) + 1 - m0 (j.val + 1)).choose
            ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2) : ℕ) : ℝ) *
          ((p / 16) ^ ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2) *
            (1 - p) ^ ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2)) / 2 ≤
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
  have hwin := hM (j.val + 1) (by omega) (by omega)
  obtain ⟨G, hG, hlog, hcard⟩ := exists_timelike_logical hd hM j hj0 hj1
  have h := hlow dec hG hlog (k := (m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2)
    (by rw [hcard]; omega) hp0 hp1
  rwa [hcard] at h

/-- **The exact error exponent of chain surgery.** For the chain surgery of `k + 1` distance-`d`
rotated surface-code patches with merge windows of at least `M ≥ 1` rounds, under location-wise
depolarizing noise of strength `p ∈ [0, 1]`, let seam `j` be merged during exactly `M` rounds
`m0, …, m1` with `1 ≤ m0` and `m1 < T`, and let `m = min(d, M)`. There is one reference syndrome
`d₀` for which the minimum-weight decoder reaches, on every input of the patches and below
threshold, the Born law up to `|faults| / (e Δ) · (2 e Δ)^m p^⌈m/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`,
and **no decoder** gets the logical `|0⟩` input closer to its Born law than
`C(m, ⌈m/2⌉) (p/16)^⌈m/2⌉ (1 - p)^⌈m/2⌉ / 2`. The decoded error is `Θ(p^⌈min(d, M)/2⌉)`: the shorter
of the distance and the merge window sets the exponent. -/
theorem chain_exact_exponent_window (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (hM : Windows k T m0 m1 M) (hM1 : 1 ≤ M) (j : Fin k)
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
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ min d M * p ^ ((min d M + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
          (chainW d k T m0 m1)),
        (((min d M).choose
            ((min d M + 1) / 2) : ℕ) : ℝ) *
          ((p / 16) ^ ((min d M + 1) / 2) *
            (1 - p) ^ ((min d M + 1) / 2)) / 2 ≤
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
  obtain ⟨G, hG, hlog, hcard⟩ : ∃ G : Finset (Mech (RQ (chainR d k) d)
      (chainSched d k T m0 m1).sh.nX (chainSched d k T m0 m1).sh.nZ
      (chainSched d k T m0 m1).sh.W T),
      Set.InjOn (mechLoc (S := (chainSched d k T m0 m1).sh) (T := T)) (G : Set _) ∧
      (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1)).IsLogical
        (F2.indicator G) ∧ G.card = min d M := by
    rcases le_total M d with h | h
    · rw [min_eq_right h, ← hL]
      exact exists_timelike_logical hd hM j hj0 hj1
    · rw [min_eq_left h]
      exact exists_spacelike_logical hd hM
  obtain ⟨d₀, hup, hlow⟩ := tvR_exact_exponent (patchZ d k) (patchZ_le_dual_bot d k) cut_isSub
    (chainE d k T m0 m1) cut_constAt detCond_patchZ _ (fun o => (hW o).1) (fun o => (hW o).2.2)
    card_sX_le card_sZ_le (le_min hd hM1) (distGE_chainJoint hd hM)
    (DistProblem.isMinWeight_minWeightDecoder _) hG hlog hcard
  rw [dataZ_dReg_chainW hd hM] at hup hlow
  exact ⟨d₀, fun hψ hnorm hp => hup hψ hnorm hw hp0 hp, fun dec => hlow dec hp0 hp1⟩

/-- **The exact error exponent of `X`-type chain surgery.** For the `X`-type chain surgery of
`k + 1` distance-`d` rotated surface-code patches with merge windows of at least `M ≥ 1` rounds,
under location-wise depolarizing noise of strength `p ∈ [0, 1]`, let seam `j` be merged during
exactly `M` rounds `m0, …, m1` with `1 ≤ m0` and `m1 < T`, and let `m = min(d, M)`. There is one
reference syndrome `d₀` for which the minimum-weight decoder reaches, on every input of the patches
and below threshold, the Born law up to
`|faults| / (e Δ) · (2 e Δ)^m p^⌈m/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`, and **no decoder** gets the
logical `|+⟩` input closer to its Born law than `C(m, ⌈m/2⌉) (p/16)^⌈m/2⌉ (1 - p)^⌈m/2⌉ / 2`. The
decoded error is `Θ(p^⌈min(d, M)/2⌉)`: the shorter of the distance and the merge window sets the
exponent. -/
theorem chainX_exact_exponent_window (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (hM : Windows k T m0 m1 M) (hM1 : 1 ≤ M) (j : Fin k)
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
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ min d M * p ^ ((min d M + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (dem (circHT (chainSched d k T m0 m1))
          (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
          (faultModelHT (chainSched d k T m0 m1))),
        (((min d M).choose
            ((min d M + 1) / 2) : ℕ) : ℝ) *
          ((p / 16) ^ ((min d M + 1) / 2) *
            (1 - p) ^ ((min d M + 1) / 2)) / 2 ≤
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
  obtain ⟨G, hG, hlog, hcard⟩ : ∃ G : Finset (Mech (RQ (chainR d k) d)
      (chainSched d k T m0 m1).sh.nX (chainSched d k T m0 m1).sh.nZ
      (chainSched d k T m0 m1).sh.W T),
      Set.InjOn (mechLoc (S := (chainSched d k T m0 m1).sh) (T := T)) (G : Set _) ∧
      (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1)).IsLogical
        (F2.indicator G) ∧ G.card = min d M := by
    rcases le_total M d with h | h
    · rw [min_eq_right h, ← hL]
      exact exists_timelike_logical hd hM j hj0 hj1
    · rw [min_eq_left h]
      exact exists_spacelike_logical hd hM
  obtain ⟨d₀, hup, hlow⟩ := tvRH_exact_exponent (patchZ d k) (patchZ_le_dual_bot d k) cut_isSub
    (chainE d k T m0 m1) cut_constAt detCond_patchZ _ (fun o => (hW o).1) (fun o => (hW o).2.2)
    card_sX_le card_sZ_le (le_min hd hM1) (distGE_chainJoint hd hM)
    (DistProblem.isMinWeight_minWeightDecoder _) hG hlog hcard
  rw [dataZ_dReg_chainW hd hM] at hup hlow
  exact ⟨d₀, fun hψ hnorm hp => hup hψ hnorm hw hp0 hp, fun dec => hlow dec hp0 hp1⟩

end TVChain
