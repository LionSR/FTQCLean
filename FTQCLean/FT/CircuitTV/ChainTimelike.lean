/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.TimelikeLower

/-!
# Lattice surgery needs a merge window of order `d`

If seam `j` of the chain surgery is merged during `L` rounds, then the readout errors of one seam
check in all `L` rounds form a timelike logical: the check is switched on at the start of the
window and off at its end, so neither end is compared, and the seam outcome reads the check once.
Under depolarizing noise of strength `p`, every decoder is then at least
`C(L, L/2+1) (p/16)^(L/2+1) (1 - p)^(L/2+1)` away from the ideal law on the logical `|0⟩` input,
while minimum-weight decoding reaches `(2 e Δ √p)^min(d, M)` below threshold. A short merge
window caps the exponent at about `L/2`, however large the distance.

## Main results

* `TVChain.zOff_seamCheck`: the seam check of seam `j` is switched on exactly in its window.
* `TVChain.chain_window_lower`: **the cluster bound and the timelike and spacelike lower
  bounds** for chain surgery with arbitrary merge windows.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open MinWeightConverse FTQCLean.Semantics

namespace TVChain

variable {d k T : ℕ} {m0 m1 : ℕ → ℕ}

/-- The seam check of seam `j`: the `Z`-plaquette at row `j (d + 1)`, column `0`, between the
seam row `j (d + 1) - 1` and the first row of patch `j`. -/
def seamCheck (d k j : ℕ) (hj : j ≤ k) : Fin (rectSched (chainR d k) d).nZ :=
  finProdFinEquiv (⟨j * (d + 1), by change _ < k * (d + 1) + d + 1; nlinarith⟩, ⟨0, by omega⟩)

theorem coordR_seamCheck (j : ℕ) (hj : j ≤ k) :
    (coordR (seamCheck d k j hj)).1.val = j * (d + 1) := by
  simp [seamCheck]

/-- **The seam check is switched on exactly in its window.** -/
theorem zOff_seamCheck (hd : 1 ≤ d) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ k) (ρ : ℕ) :
    zOff (chainOff d m0 m1 ρ) (seamCheck d k j hj) = !decide (m0 j ≤ ρ ∧ ρ ≤ m1 j) := by
  have hrow := coordR_seamCheck (d := d) (k := k) j hj
  have h1 : 1 ≤ j * (d + 1) := by nlinarith
  have hs : seamOff d (j * (d + 1) - 1) = true := by
    simp only [seamOff, decide_eq_true_eq]
    rw [Nat.sub_add_cancel h1, Nat.mul_mod_left]
  have hn : seamOff d (j * (d + 1)) = false := by
    simp only [seamOff, decide_eq_false_iff_not]
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod_of_dvd _ (dvd_refl _),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hidx : (j * (d + 1) - 1 + 1) / (d + 1) = j := by
    rw [Nat.sub_add_cancel h1, Nat.mul_div_cancel _ (by omega)]
  simp only [zOff, hrow, chainOff, hs, hn, hidx, Bool.true_and, Bool.false_and, Bool.or_false]

theorem seamCheck_mem_seamBand (hd : 1 ≤ d) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ k) :
    seamCheck d k j hj ∈ seamBand d k j := by
  have hrow := coordR_seamCheck (d := d) (k := k) j hj
  have h1 : 2 ≤ j * (d + 1) := by nlinarith
  rw [seamBand, band, mem_filter, hrow]
  refine ⟨mem_univ _, ?_⟩
  simp only [sRow]
  omega

/-- The `Z`-detectors of the chain are deterministic on the `|0⟩` input of the patches. -/
theorem detCond_patchZ : ∀ c ∉ chainE d k T m0 m1,
    DetCond (S := chainSched d k T m0 m1) (patchZ d k).dual (detRow c) :=
  cut_detCond (patchZ d k).dual fun b hb _ => by
    rw [LinearCode.dual_dual]; exact Submodule.subset_span ⟨b, hb, rfl⟩

/-- On the data qubits the seam and patch observables are the logical words of the chain. -/
theorem dataZ_dReg_chainW {M : ℕ} (hd : 1 ≤ d) (hM : Windows k T m0 m1 M) :
    (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
      (dReg (S := chainSched d k T m0 m1) (chainW d k T m0 m1 o) 0)) =
      fun o => dataZ (chainLog d k o) :=
  funext fun o => by rw [dReg_chainW_zero hd hM]

/-- **The timelike logical of a merge window.** The readout errors of the seam check of seam `j` in
its window `m0, …, m1`, with `1 ≤ m0` and `m1 < T`, are at distinct locations and form an
undetectable logical error of the seam outcome; there are `m1 + 1 - m0` of them. -/
theorem exists_timelike_logical {M : ℕ} (hd : 1 ≤ d) (hM : Windows k T m0 m1 M) (j : Fin k)
    (hj0 : 1 ≤ m0 (j.val + 1)) (hj1 : m1 (j.val + 1) < T) :
    ∃ G : Finset (Mech (RQ (chainR d k) d) (chainSched d k T m0 m1).sh.nX
        (chainSched d k T m0 m1).sh.nZ (chainSched d k T m0 m1).sh.W T),
      Set.InjOn (mechLoc (S := (chainSched d k T m0 m1).sh) (T := T)) (G : Set _) ∧
      (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1)).IsLogical
        (F2.indicator G) ∧ G.card = m1 (j.val + 1) + 1 - m0 (j.val + 1) := by
  have hW := chainW_detCond hd hM ⊥ (fun _ _ _ => mem_dual_bot_chain _)
    (fun _ _ => mem_dual_bot_chain _)
  have hwin := hM (j.val + 1) (by omega) (by omega)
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
  exact ⟨_, mechLoc_injOn_roZSet (S := chainSched d k T m0 m1) b _, hlog, hcard⟩

/-- **The spacelike logical of the first patch.** Idle `X` errors on the first column of the first
patch are at distinct locations and form an undetectable logical error; there are `d` of them. -/
theorem exists_spacelike_logical {M : ℕ} (hd : 1 ≤ d) (hM : Windows k T m0 m1 M) :
    ∃ G : Finset (Mech (RQ (chainR d k) d) (chainSched d k T m0 m1).sh.nX
        (chainSched d k T m0 m1).sh.nZ (chainSched d k T m0 m1).sh.W T),
      Set.InjOn (mechLoc (S := (chainSched d k T m0 m1).sh) (T := T)) (G : Set _) ∧
      (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1)).IsLogical
        (F2.indicator G) ∧ G.card = d := by
  have hW := chainW_detCond hd hM ⊥ (fun _ _ _ => mem_dual_bot_chain _)
    (fun _ _ => mem_dual_bot_chain _)
  have ho : dReg (S := chainSched d k T m0 m1) (chainW d k T m0 m1 (.inr 0)) 0 ⬝ᵥ
      F2.indicator (patchCol d k) ≠ 0 := by
    rw [indicator_patchCol, dReg_chainW_zero hd hM]
    simp only [chainLog, Fin.val_zero, zero_mul]
    rw [zrow_dotProduct_xcolLow (by change 0 < k * (d + 1) + d; omega) (by omega) (by omega)]
    exact one_ne_zero
  have hlog := isLogical_idleSet (S := chainSched d k T m0 m1) (patchZ d k)
    (chainE d k T m0 m1) detCond_patchZ (chainW d k T m0 m1) (fun o => (hW o).1)
    (by rw [indicator_patchCol]; exact xcolLow_mem_dual_patchZ d k) ho
  have hcard : (idleSet (chainSched d k T m0 m1) (patchCol d k)).card = d := by
    rw [card_idleSet, card_patchCol d k hd]
  exact ⟨_, mechLoc_injOn_idleSet (S := chainSched d k T m0 m1) _, hlog, hcard⟩

/-- **Lattice surgery needs a merge window of order `d`.** For the chain surgery of `k + 1`
distance-`d` rotated surface-code patches with merge windows of at least `M ≥ 1` rounds, under
location-wise depolarizing noise of strength `p ∈ [0, 1]`, let seam `j` be merged in the rounds
`m0, …, m1` with `1 ≤ m0` and `m1 < T`, and let `L = m1 + 1 - m0`. There is one reference
syndrome `d₀` for which:
* the minimum-weight decoder reaches, on every input `ψ` of the patches and below threshold, the
  Born law of the seam and patch observables up to
  `|faults| / (e Δ) · (2 e Δ √p)^min(d, M) / (1 - 2 e Δ √p)`;
* **no decoder** gets the logical `|0⟩` input closer to its Born law than
  `C(L, L/2+1) (p/16)^(L/2+1) (1 - p)^(L/2+1)` (timelike: the readout errors of the seam check of
  seam `j` in its window form an undetectable logical error of the seam outcome), nor than
  `C(d, d/2+1) (p/16)^(d/2+1) (1 - p)^(d/2+1)` (spacelike: idle `X` errors on the first column).

When every window has length `M`, the decoded error is therefore `p^Θ(min(d, M))`. -/
theorem chain_window_lower (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (hM : Windows k T m0 m1 M) (hM1 : 1 ≤ M) (j : Fin k) (hj0 : 1 ≤ m0 (j.val + 1))
    (hj1 : m1 (j.val + 1) < T) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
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
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ min d M /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      (∀ dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
          (chainW d k T m0 m1)),
        (((m1 (j.val + 1) + 1 - m0 (j.val + 1)).choose
            ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1) : ℕ) : ℝ) *
          ((p / 16) ^ ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1) *
            (1 - p) ^ ((m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1)) ≤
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
                (patchZ d k) (patchZ_le_dual_bot d k))))) ∧
      ∀ dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
          (chainW d k T m0 m1)),
        ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) * (1 - p) ^ (d / 2 + 1)) ≤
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
  have e := dataZ_dReg_chainW (T := T) hd hM
  obtain ⟨d₀, hup, hlow⟩ := tvR_threshold_depol_logical (patchZ d k) (patchZ_le_dual_bot d k)
    cut_isSub (chainE d k T m0 m1) cut_constAt detCond_patchZ _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le (le_min hd hM1) hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, fun dec => ?_, fun dec => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    rwa [e] at h
  · have hwin := hM (j.val + 1) (by omega) (by omega)
    obtain ⟨G, hG, hlog, hcard⟩ := exists_timelike_logical hd hM j hj0 hj1
    have h := hlow dec hG hlog (k := (m1 (j.val + 1) + 1 - m0 (j.val + 1)) / 2 + 1)
      (by rw [hcard]; omega) (by rw [hcard]; omega) hp0 hp1
    rw [e, hcard] at h
    exact h
  · obtain ⟨G, hG, hlog, hcard⟩ := exists_spacelike_logical (T := T) hd hM
    have h := hlow dec hG hlog (k := d / 2 + 1) (by rw [hcard]; omega) (by rw [hcard]; omega)
      hp0 hp1
    rw [e, hcard] at h
    exact h

/-- **The spacelike sandwich for chain surgery with arbitrary merge windows.** For the chain
surgery of `k + 1` distance-`d` rotated surface-code patches with merge windows of at least
`M ≥ 1` rounds, under location-wise depolarizing noise of strength `p ∈ [0, 1]`, there is one
reference syndrome `d₀` for which the minimum-weight decoder reaches the cluster bound with
exponent `min(d, M)` below threshold, and no decoder gets the logical `|0⟩` input closer to its
Born law than `C(d, d/2+1) (p/16)^(d/2+1) (1 - p)^(d/2+1)`. -/
theorem chain_window_spacelike (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d)
    (hM : Windows k T m0 m1 M) (hM1 : 1 ≤ M) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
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
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ min d M /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
          (chainW d k T m0 m1)),
        ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) * (1 - p) ^ (d / 2 + 1)) ≤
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
  have e := dataZ_dReg_chainW (T := T) hd hM
  obtain ⟨d₀, hup, hlow⟩ := tvR_threshold_depol_logical (patchZ d k) (patchZ_le_dual_bot d k)
    cut_isSub (chainE d k T m0 m1) cut_constAt detCond_patchZ _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le (le_min hd hM1) hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, fun dec => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    rwa [e] at h
  · obtain ⟨G, hG, hlog, hcard⟩ := exists_spacelike_logical (T := T) hd hM
    have h := hlow dec hG hlog (k := d / 2 + 1) (by rw [hcard]; omega) (by rw [hcard]; omega)
      hp0 hp1
    rw [e, hcard] at h
    exact h

/-- **Surface-code memory for any number of rounds.** For the `T`-round memory of the
distance-`d` rotated surface code under location-wise depolarizing noise of strength `p ∈ [0, 1]`,
there is one reference syndrome `d₀` for which:
* the minimum-weight decoder reaches, on every input `ψ` of the patch and below threshold, the
  Born law of the logical `Z` up to `|faults| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`;
* **no decoder** gets the logical `|0⟩` input closer to its Born law than
  `C(d, d/2+1) (p/16)^(d/2+1) (1 - p)^(d/2+1)`. -/
theorem memory_rounds_sandwich (d T : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) T → F2) → ℂ},
        ψ ∈ (patchCode d 0 T).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (chainSched d 0 T (fun _ => 0) (fun _ => 0)))
              (detectorsTM (chainSched d 0 T (fun _ => 0) (fun _ => 0))
                (chainE d 0 T (fun _ => 0) (fun _ => 0)) (chainW d 0 T (fun _ => 0) (fun _ => 0)))
              (faultModelT (chainSched d 0 T (fun _ => 0) (fun _ => 0)))
              (memDemTM (chainSched d 0 T (fun _ => 0) (fun _ => 0))
                (chainE d 0 T (fun _ => 0) (fun _ => 0))
                (chainW d 0 T (fun _ => 0) (fun _ => 0))).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
                (rectSched (chainR d 0) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (memDemTM (chainSched d 0 T (fun _ => 0) (fun _ => 0))
          (chainE d 0 T (fun _ => 0) (fun _ => 0)) (chainW d 0 T (fun _ => 0) (fun _ => 0))),
        ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) * (1 - p) ^ (d / 2 + 1)) ≤
          tvDist (mixedDecodedOutLaw (circT (chainSched d 0 T (fun _ => 0) (fun _ => 0)))
              (detectorsTM (chainSched d 0 T (fun _ => 0) (fun _ => 0))
                (chainE d 0 T (fun _ => 0) (fun _ => 0)) (chainW d 0 T (fun _ => 0) (fun _ => 0)))
              (faultModelT (chainSched d 0 T (fun _ => 0) (fun _ => 0))) dec d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d 0) d) (T := T) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))
                (star (zeroInput (S := rectSched (chainR d 0) d) (T := T) (patchZ d 0)
                  (patchZ_le_dual_bot d 0))))
              (depolWeight (rectSched (chainR d 0) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := T)
              (chainLog d 0 o)) (zeroInput (S := rectSched (chainR d 0) d) (T := T)
                (patchZ d 0) (patchZ_le_dual_bot d 0)))) := by
  have h := chain_window_spacelike d 0 T (fun _ => 0) (fun _ => 0) d hd
    (fun _ h1 h2 => absurd h2 (by omega)) hd hp0 hp1
  rwa [min_self] at h

end TVChain
