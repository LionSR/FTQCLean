/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.SharpEven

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
        (((m1 (j.val + 1) + 1 - m0 (j.val + 1)).choose
            ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2) : ℕ) : ℝ) *
          ((p / 16) ^ ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2) *
            (1 - p) ^ ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2)) / 2 ≤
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
  · have hwin := hM (j.val + 1) (by omega) (by omega)
    set b := seamCheck d k (j.val + 1) (by omega) with hbdef
    have hzo := zOff_seamCheck (k := k) (m0 := m0) (m1 := m1) hd (j := j.val + 1) (by omega)
      (by omega)
    have hE0 : ∀ t : Fin (T + 2), t.val = m0 (j.val + 1) → (t, b) ∈ chainE d k T m0 m1 := by
      intro t ht
      simp only [chainE, chgE, mem_filter, mem_univ, true_and]
      refine Or.inr ⟨by omega, by omega, ?_⟩
      rw [hzo, hzo, ht, decide_eq_true (by omega : m0 (j.val + 1) ≤ m0 (j.val + 1) ∧
          m0 (j.val + 1) ≤ m1 (j.val + 1)),
        decide_eq_false (by omega : ¬ (m0 (j.val + 1) ≤ m0 (j.val + 1) - 1 ∧
          m0 (j.val + 1) - 1 ≤ m1 (j.val + 1)))]
      decide
    have hE1 : ∀ t : Fin (T + 2), t.val = m1 (j.val + 1) + 1 →
        (t, b) ∈ chainE d k T m0 m1 := by
      intro t ht
      simp only [chainE, chgE, mem_filter, mem_univ, true_and]
      refine Or.inr ⟨by omega, by omega, ?_⟩
      rw [hzo, hzo, ht, Nat.add_sub_cancel,
        decide_eq_false (by omega : ¬ (m0 (j.val + 1) ≤ m1 (j.val + 1) + 1 ∧
          m1 (j.val + 1) + 1 ≤ m1 (j.val + 1))),
        decide_eq_true (by omega : m0 (j.val + 1) ≤ m1 (j.val + 1) ∧
          m1 (j.val + 1) ≤ m1 (j.val + 1))]
      decide
    have ho : ∑ r ∈ window T (m0 (j.val + 1)) (m1 (j.val + 1)),
        chainW d k T m0 m1 (.inl j) (mIdx (Sum.inl (r, b))) ≠ 0 := by
      have hbB : b ∈ seamBand d k (j.val + 1) :=
        seamCheck_mem_seamBand (k := k) hd (j := j.val + 1) (by omega) (by omega)
      rw [chainW_inl hM, sum_congr rfl fun r _ =>
        rMask_apply_inl (S := chainSched d k T m0 m1) _ _ r b]
      simp only [hbB, and_true]
      rw [sum_ite_eq']
      simp only [window, mem_filter, mem_univ, le_refl, hwin.1, and_self, ↓reduceIte]
      exact one_ne_zero
    have hlog := isLogical_roZSet (S := chainSched d k T m0 m1) (chainE d k T m0 m1)
      (chainW d k T m0 m1)
      (fun o => (hW o).1) b hwin.1 hj1 hE0 hE1 ho
    have hcard : (roZSet (chainSched d k T m0 m1) b
        (window T (m0 (j.val + 1)) (m1 (j.val + 1)))).card =
        m1 (j.val + 1) + 1 - m0 (j.val + 1) := by
      rw [card_roZSet, card_window hj1.le]
    have h := hlow dec (mechLoc_injOn_roZSet (S := chainSched d k T m0 m1) b _) hlog
      (k := (m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2) (by rw [hcard]; omega) hp0 hp1
    rw [e, hcard] at h
    exact h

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
        (((m1 (j.val + 1) + 1 - m0 (j.val + 1)).choose
            ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2) : ℕ) : ℝ) *
          ((p / 16) ^ ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2) *
            (1 - p) ^ ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2)) / 2 ≤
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
  · have hwin := hM (j.val + 1) (by omega) (by omega)
    set b := seamCheck d k (j.val + 1) (by omega) with hbdef
    have hzo := zOff_seamCheck (k := k) (m0 := m0) (m1 := m1) hd (j := j.val + 1) (by omega)
      (by omega)
    have hE0 : ∀ t : Fin (T + 2), t.val = m0 (j.val + 1) → (t, b) ∈ chainE d k T m0 m1 := by
      intro t ht
      simp only [chainE, chgE, mem_filter, mem_univ, true_and]
      refine Or.inr ⟨by omega, by omega, ?_⟩
      rw [hzo, hzo, ht, decide_eq_true (by omega : m0 (j.val + 1) ≤ m0 (j.val + 1) ∧
          m0 (j.val + 1) ≤ m1 (j.val + 1)),
        decide_eq_false (by omega : ¬ (m0 (j.val + 1) ≤ m0 (j.val + 1) - 1 ∧
          m0 (j.val + 1) - 1 ≤ m1 (j.val + 1)))]
      decide
    have hE1 : ∀ t : Fin (T + 2), t.val = m1 (j.val + 1) + 1 →
        (t, b) ∈ chainE d k T m0 m1 := by
      intro t ht
      simp only [chainE, chgE, mem_filter, mem_univ, true_and]
      refine Or.inr ⟨by omega, by omega, ?_⟩
      rw [hzo, hzo, ht, Nat.add_sub_cancel,
        decide_eq_false (by omega : ¬ (m0 (j.val + 1) ≤ m1 (j.val + 1) + 1 ∧
          m1 (j.val + 1) + 1 ≤ m1 (j.val + 1))),
        decide_eq_true (by omega : m0 (j.val + 1) ≤ m1 (j.val + 1) ∧
          m1 (j.val + 1) ≤ m1 (j.val + 1))]
      decide
    have ho : ∑ r ∈ window T (m0 (j.val + 1)) (m1 (j.val + 1)),
        chainW d k T m0 m1 (.inl j) (mIdx (Sum.inl (r, b))) ≠ 0 := by
      have hbB : b ∈ seamBand d k (j.val + 1) :=
        seamCheck_mem_seamBand (k := k) hd (j := j.val + 1) (by omega) (by omega)
      rw [chainW_inl hM, sum_congr rfl fun r _ =>
        rMask_apply_inl (S := chainSched d k T m0 m1) _ _ r b]
      simp only [hbB, and_true]
      rw [sum_ite_eq']
      simp only [window, mem_filter, mem_univ, le_refl, hwin.1, and_self, ↓reduceIte]
      exact one_ne_zero
    have hlog := isLogical_roZSet (S := chainSched d k T m0 m1) (chainE d k T m0 m1)
      (chainW d k T m0 m1)
      (fun o => (hW o).1) b hwin.1 hj1 hE0 hE1 ho
    have hcard : (roZSet (chainSched d k T m0 m1) b
        (window T (m0 (j.val + 1)) (m1 (j.val + 1)))).card =
        m1 (j.val + 1) + 1 - m0 (j.val + 1) := by
      rw [card_roZSet, card_window hj1.le]
    have h := hlow dec (mechLoc_injOn_roZSet (S := chainSched d k T m0 m1) b _) hlog
      (k := (m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2) (by rw [hcard]; omega) hp0 hp1
    rw [e, hcard] at h
    exact h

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
        (((min d M).choose
            ((min d M + 1) / 2) : ℕ) : ℝ) *
          ((p / 16) ^ ((min d M + 1) / 2) *
            (1 - p) ^ ((min d M + 1) / 2)) / 2 ≤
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
  have h0 : (0 : ℝ) ≤ 1 - p := by linarith
  rcases le_or_gt M d with hMd | hdM
  · rw [min_eq_right hMd]
    rcases Nat.mod_two_eq_zero_or_one M with he | ho
    · obtain ⟨d₀, h1, h2⟩ := chain_window_timelike_even d k T m0 m1 M hd hM hM1 j hj0 hj1
        (by rw [hL]; exact he) hp0 hp1
      refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, fun dec => ?_⟩
      · have h := h1 hψ hnorm hp
        rwa [min_eq_right hMd] at h
      · have h := h2 dec
        rw [hL] at h
        rw [show (M + 1) / 2 = M / 2 by omega]
        exact h
    · obtain ⟨d₀, h1, h2⟩ := chain_exact_exponent_time d k T m0 m1 M hd hM hM1 ho hMd j hj0 hj1
        hL hp0 hp1
      refine ⟨d₀, h1, fun dec => le_trans ?_ (h2 dec)⟩
      have := mul_nonneg (Nat.cast_nonneg (M.choose ((M + 1) / 2)) : (0 : ℝ) ≤ _)
        (mul_nonneg (pow_nonneg (div_nonneg hp0 (by norm_num : (0 : ℝ) ≤ 16)) ((M + 1) / 2))
          (pow_nonneg h0 ((M + 1) / 2)))
      linarith
  · rw [min_eq_left hdM.le]
    rcases Nat.mod_two_eq_zero_or_one d with he | ho
    · rw [show (d + 1) / 2 = d / 2 by omega]
      exact chain_exact_exponent_even d k T m0 m1 M hd he hM hdM.le hp0 hp1
    · obtain ⟨d₀, h1, h2⟩ := chain_exact_exponent d k T m0 m1 M hd ho hM hdM.le hp0 hp1
      refine ⟨d₀, h1, fun dec => le_trans ?_ (h2 dec)⟩
      have := mul_nonneg (Nat.cast_nonneg (d.choose ((d + 1) / 2)) : (0 : ℝ) ≤ _)
        (mul_nonneg (pow_nonneg (div_nonneg hp0 (by norm_num : (0 : ℝ) ≤ 16)) ((d + 1) / 2))
          (pow_nonneg h0 ((d + 1) / 2)))
      linarith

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
        (((min d M).choose
            ((min d M + 1) / 2) : ℕ) : ℝ) *
          ((p / 16) ^ ((min d M + 1) / 2) *
            (1 - p) ^ ((min d M + 1) / 2)) / 2 ≤
          tvDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelHT (chainSched d k T m0 m1)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d k) d) T)
                (star (plusInput (rectSched (chainR d k) d) T)))
              (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) (plusInput (rectSched (chainR d k) d) T))) := by
  have h0 : (0 : ℝ) ≤ 1 - p := by linarith
  rcases le_or_gt M d with hMd | hdM
  · rw [min_eq_right hMd]
    rcases Nat.mod_two_eq_zero_or_one M with he | ho
    · obtain ⟨d₀, h1, h2⟩ := chainX_window_timelike_even d k T m0 m1 M hd hM hM1 j hj0 hj1
        (by rw [hL]; exact he) hp0 hp1
      refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, fun dec => ?_⟩
      · have h := h1 hψ hnorm hp
        rwa [min_eq_right hMd] at h
      · have h := h2 dec
        rw [hL] at h
        rw [show (M + 1) / 2 = M / 2 by omega]
        exact h
    · obtain ⟨d₀, h1, h2⟩ := chainX_exact_exponent_time d k T m0 m1 M hd hM hM1 ho hMd j hj0 hj1
        hL hp0 hp1
      refine ⟨d₀, h1, fun dec => le_trans ?_ (h2 dec)⟩
      have := mul_nonneg (Nat.cast_nonneg (M.choose ((M + 1) / 2)) : (0 : ℝ) ≤ _)
        (mul_nonneg (pow_nonneg (div_nonneg hp0 (by norm_num : (0 : ℝ) ≤ 16)) ((M + 1) / 2))
          (pow_nonneg h0 ((M + 1) / 2)))
      linarith
  · rw [min_eq_left hdM.le]
    rcases Nat.mod_two_eq_zero_or_one d with he | ho
    · rw [show (d + 1) / 2 = d / 2 by omega]
      exact chainX_exact_exponent_even d k T m0 m1 M hd he hM hdM.le hp0 hp1
    · obtain ⟨d₀, h1, h2⟩ := chainX_exact_exponent d k T m0 m1 M hd ho hM hdM.le hp0 hp1
      refine ⟨d₀, h1, fun dec => le_trans ?_ (h2 dec)⟩
      have := mul_nonneg (Nat.cast_nonneg (d.choose ((d + 1) / 2)) : (0 : ℝ) ≤ _)
        (mul_nonneg (pow_nonneg (div_nonneg hp0 (by norm_num : (0 : ℝ) ≤ 16)) ((d + 1) / 2))
          (pow_nonneg h0 ((d + 1) / 2)))
      linarith

end TVChain
