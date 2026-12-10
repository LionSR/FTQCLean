/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.RoundsLower

/-!
# The logical error of lattice surgery grows with the number of rounds

After the merge window of the first seam, the first column of the first patch commutes with every
`Z`-check of the chain, and the observables seen by idle faults no longer change. The idle `X`
faults on this column at the start of each such round are disjoint logical fault paths, so the
parity lower bound applies with one block per round: no decoder of the chain surgery gets closer to
the Born law than `(1 - (1 - C(d, w) (p/16)^w (1 - p)^w)^(T - m1 1)) / 2`.

## Main results

* `TVChain.chain_rounds`, `TVChain.chainX_rounds`: the sharp cluster bound together with this
  lower bound, for `Z`- and `X`-type surgery.
* `TVChain.chain_theta`, `TVChain.chainX_theta`: both bounds explicit and linear in the number of
  rounds.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open MinWeightConverse FTQCLean.Semantics

namespace TVChain

variable {d k T : ℕ} {m0 m1 : ℕ → ℕ}

/-- A `Z`-check off the first seam row meets the first column of the first patch evenly, in every
round. -/
theorem hZ_dot_xcolLow_of_row_ne (t : Fin (T + 1)) {b : Fin (rectSched (chainR d k) d).nZ}
    (h : (coordR b).1.val ≠ d) :
    (chainSched d k T m0 m1).hZ t b ⬝ᵥ xcolLow (chainR d k) d d 0 = 0 := by
  rw [cut_hZ]
  split_ifs
  · exact zero_dotProduct _
  · obtain ⟨⟨r', c⟩, rfl⟩ := finProdFinEquiv.surjective b
    rw [coordR_apply] at h
    exact hZ_dotProduct_xcolLow r' c 0 (Or.inl h)

/-- **After the merge window of the first seam**, every `Z`-check meets the first column of the
first patch evenly. -/
theorem hZ_dot_xcolLow_after (hd : 1 ≤ d) {t : Fin (T + 1)} (ht : m1 1 < t.val)
    (b : Fin (rectSched (chainR d k) d).nZ) :
    (chainSched d k T m0 m1).hZ t b ⬝ᵥ xcolLow (chainR d k) d d 0 = 0 := by
  by_cases h : (coordR b).1.val = d
  · have hc : chainOff d m0 m1 t.val d = true := by
      have e : (d + 1) / (d + 1) = 1 := Nat.div_self (by omega)
      simp only [chainOff, seamOff, Nat.mod_self, decide_true, e, Bool.true_and,
        Bool.not_eq_true', decide_eq_false_iff_not, not_and, not_le]
      intro _
      exact ht
    have hz : zOff (chainOff d m0 m1 t.val) b = true := by
      simp only [zOff, h, hc, Bool.or_true]
    rw [cut_hZ]
    simp [hz]
  · exact hZ_dot_xcolLow_of_row_ne t h

/-- The observable overlaps of the first column of the first patch after the first merge
window. -/
noncomputable def colOverlap (d k : ℕ) : Fin k ⊕ Fin (k + 1) → F2 :=
  Sum.elim (fun _ => 0) fun j => zrow (chainR d k) d (j.val * (d + 1)) ⬝ᵥ xcolLow (chainR d k) d d 0

theorem colOverlap_ne_zero (hd : 1 ≤ d) : colOverlap d k ≠ 0 := by
  intro h
  have h0 := congrFun h (.inr 0)
  simp only [colOverlap, Sum.elim_inr, Fin.val_zero, zero_mul, Pi.zero_apply] at h0
  rw [zrow_dotProduct_xcolLow (by change 0 < k * (d + 1) + d; omega) (by omega) (by omega)] at h0
  exact one_ne_zero h0

theorem dReg_chainW_dot_after (hd : 1 ≤ d) {M : ℕ} (hM : Windows k T m0 m1 M) {r : Fin (T + 1)}
    (hr : m1 1 < r.val) (o : Fin k ⊕ Fin (k + 1)) :
    dReg (S := chainSched d k T m0 m1) (chainW d k T m0 m1 o) r.val ⬝ᵥ
      xcolLow (chainR d k) d d 0 = colOverlap d k o := by
  rcases o with j | j
  · simp only [chainW, colOverlap, Sum.elim_inl, dReg_rMask]
    split_ifs with h
    · have hw := hM 1 le_rfl (by have := j.isLt; omega)
      have hj : j.val ≠ 0 := by
        intro hj0
        have h1 : j.val + 1 = 1 := by omega
        rw [h1] at h
        have := min_le_left (m0 1) T
        omega
      rw [zU, sum_dotProduct]
      refine Finset.sum_eq_zero fun b hb => hZ_dot_xcolLow_of_row_ne _ ?_
      rw [seamBand, band, mem_filter] at hb
      have h2 : 2 * (d + 1) ≤ (j.val + 1) * (d + 1) := Nat.mul_le_mul_right _ (by omega)
      have h3 := hb.2.1
      unfold sRow at h3
      omega
    · exact zero_dotProduct _
  · simp only [chainW, colOverlap, Sum.elim_inr, dReg_obsRow]

theorem card_rounds_after {a : ℕ} (ha : a ≤ T) :
    (univ.filter fun r : Fin (T + 1) => a < r.val).card = T - a := by
  have e : (univ.filter fun r : Fin (T + 1) => a < r.val) = Finset.Ioi ⟨a, by omega⟩ := by
    ext r
    simp [Fin.lt_def]
  rw [e, Fin.card_Ioi]
  simp

/-- **The logical error of lattice surgery grows with the number of rounds.** For the chain
surgery of `k + 1 ≥ 2` distance-`d` rotated surface-code patches with merge windows of at least
`M ≥ 1` rounds, under location-wise depolarizing noise of strength `p ∈ [0, 1]`, there is one
reference syndrome `d₀` for which the minimum-weight decoder reaches, on every input of the patches
and below threshold, the Born law up to the sharp cluster bound with exponent `⌈min(d, M)/2⌉`, and
**no decoder** gets the logical `|0⟩` input closer to its Born law than
`(1 - (1 - C(d, w) (p/16)^w (1 - p)^w)^(T - m1 1)) / 2`, for every `w` with `d < 2w ≤ 2d`: one
spacelike fault path per round after the merge window of the first seam. -/
theorem chain_rounds (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k)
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
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ min d M * p ^ ((min d M + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
          (chainW d k T m0 m1)), ∀ {w : ℕ}, d < 2 * w → w ≤ d →
        (1 - (1 - (d.choose w : ℝ) * ((p / 16) ^ w * (1 - p) ^ w)) ^ (T - m1 1)) / 2 ≤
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
  obtain ⟨d₀, hup, hlow⟩ := tvR_threshold_depol_rounds_on (patchZ d k) (patchZ_le_dual_bot d k)
    cut_isSub (chainE d k T m0 m1) cut_constAt hdet _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le (le_min hd hM1) hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, fun dec w hw1 hw2 => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    rwa [e] at h
  · have hT : m1 1 ≤ T := (hM 1 le_rfl hk).2.1
    have hcard : (patchCol d k).card = d := card_patchCol d k hd
    have h := hlow dec (univ.filter fun r : Fin (T + 1) => m1 1 < r.val) (X := patchCol d k)
      (fun r hr c _ => by
        rw [indicator_patchCol]
        exact dReg_detRow_dotProduct_of_ge (S := chainSched d k T m0 m1) (r := r)
          (fun r' hr' b => hZ_dot_xcolLow_after hd (lt_of_lt_of_le (mem_filter.1 hr).2 hr') b) c)
      (colOverlap_ne_zero hd)
      (fun o r hr => by
        rw [indicator_patchCol]
        exact dReg_chainW_dot_after hd hM (mem_filter.1 hr).2 o)
      (k := w) (by rw [hcard]; omega) (by rw [hcard]; omega) hp0 hp1
    rw [e, hcard, card_rounds_after hT] at h
    exact h

/-- **The logical error of `X`-type lattice surgery grows with the number of rounds.** For the
Hadamard dual of the chain surgery of `k + 1 ≥ 2` distance-`d` rotated surface-code patches with
merge windows of at least `M ≥ 1` rounds, under location-wise depolarizing noise of strength
`p ∈ [0, 1]`, there is one reference syndrome `d₀` for which the minimum-weight decoder reaches, on
every input of the patches and below threshold, the Born law up to the sharp cluster bound with
exponent `⌈min(d, M)/2⌉`, and **no decoder** gets the logical `|+⟩` input closer to its Born law
than `(1 - (1 - C(d, w) (p/16)^w (1 - p)^w)^(T - m1 1)) / 2`, for every `w` with `d < 2w ≤ 2d`: one
spacelike fault path per round after the merge window of the first seam. -/
theorem chainX_rounds (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hM : Windows k T m0 m1 M) (hM1 : 1 ≤ M) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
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
          (faultModelHT (chainSched d k T m0 m1))), ∀ {w : ℕ}, d < 2 * w → w ≤ d →
        (1 - (1 - (d.choose w : ℝ) * ((p / 16) ^ w * (1 - p) ^ w)) ^ (T - m1 1)) / 2 ≤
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
  obtain ⟨d₀, hup, hlow⟩ := tvRH_threshold_depol_rounds_on (patchZ d k) (patchZ_le_dual_bot d k)
    cut_isSub (chainE d k T m0 m1) cut_constAt hdet _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le (le_min hd hM1) hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, fun dec w hw1 hw2 => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    rwa [e] at h
  · have hT : m1 1 ≤ T := (hM 1 le_rfl hk).2.1
    have hcard : (patchCol d k).card = d := card_patchCol d k hd
    have h := hlow dec (univ.filter fun r : Fin (T + 1) => m1 1 < r.val) (X := patchCol d k)
      (fun r hr c _ => by
        rw [indicator_patchCol]
        exact dReg_detRow_dotProduct_of_ge (S := chainSched d k T m0 m1) (r := r)
          (fun r' hr' b => hZ_dot_xcolLow_after hd (lt_of_lt_of_le (mem_filter.1 hr).2 hr') b) c)
      (colOverlap_ne_zero hd)
      (fun o r hr => by
        rw [indicator_patchCol]
        exact dReg_chainW_dot_after hd hM (mem_filter.1 hr).2 o)
      (k := w) (by rw [hcard]; omega) (by rw [hcard]; omega) hp0 hp1
    rw [e, hcard, card_rounds_after hT] at h
    exact h

/-- The number of fault mechanisms of `T + 1` rounds on a chain of `k + 1` patches. -/
theorem card_mech_chainT_le (d k T : ℕ) :
    (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
      (rectSched (chainR d k) d).nZ 4 T) : ℝ) ≤
      140 * ((k : ℝ) + 1) * ((T : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 := by
  have h : Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
      (rectSched (chainR d k) d).nZ 4 T) =
      (T + 1) * (3 * ((k * (d + 1) + d) * d) +
        16 * 4 * ((k * (d + 1) + d + 1) * (d + 1)) +
        16 * 4 * ((k * (d + 1) + d + 1) * (d + 1)) + 3 * ((k * (d + 1) + d + 1) * (d + 1)) +
        4 * ((k * (d + 1) + d + 1) * (d + 1))) + (k * (d + 1) + d) * d := by
    refine (card_mech (S := rectSched (chainR d k) d) (T := T)).trans ?_
    simp only [rectSched, Fintype.card_prod, Fintype.card_fin]
  have hn : Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
      (rectSched (chainR d k) d).nZ 4 T) ≤ 140 * (k + 1) * (T + 1) * (d + 1) ^ 2 := by
    rw [h]
    have e1 : (k * (d + 1) + d + 1) * (d + 1) = (k + 1) * (d + 1) ^ 2 := by ring
    have e2 : (k * (d + 1) + d) * d ≤ (k + 1) * (d + 1) ^ 2 := by nlinarith
    rw [e1, show 140 * (k + 1) * (T + 1) * (d + 1) ^ 2 =
      140 * (T + 1) * ((k + 1) * (d + 1) ^ 2) by ring]
    generalize (k * (d + 1) + d) * d = X at e2 ⊢
    generalize (k + 1) * (d + 1) ^ 2 = Y at e2 ⊢
    have h3 : (T + 1) * X ≤ (T + 1) * Y := Nat.mul_le_mul_left _ e2
    have h4 : X ≤ (T + 1) * Y := e2.trans (Nat.le_mul_of_pos_left _ (by omega))
    nlinarith
  exact_mod_cast hn

/-- **The decoded error of lattice surgery is linear in the number of rounds.** For the chain
surgery of `k + 1 ≥ 2` distance-`d` rotated surface-code patches with merge windows of at least
`M ≥ 1` rounds, under location-wise depolarizing noise of strength `p` below threshold, there is one
reference syndrome `d₀` for which, on the logical `|0⟩` input, no decoder is closer to the Born law
than `n a / (2 (1 + n a))` with `n = T - m1 1` the number of rounds after the first merge window and
`a = C(d, w) (p/16)^w (1 - p)^w`, `d < 2w ≤ 2d`, while minimum-weight decoding is within
`140 (k + 1) (T + 1) (d + 1)^2 / (e Δ) · (2 e Δ)^m p^⌈m/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)` with
`m = min(d, M)`.
-/
theorem chain_theta (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hM : Windows k T m0 m1 M) (hM1 : 1 ≤ M) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ dec : Decoder (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
          (chainW d k T m0 m1)), ∀ {w : ℕ}, d < 2 * w → w ≤ d →
        ((T - m1 1 : ℕ) : ℝ) * ((d.choose w : ℝ) * ((p / 16) ^ w * (1 - p) ^ w)) /
            (2 * (1 + ((T - m1 1 : ℕ) : ℝ) * ((d.choose w : ℝ) * ((p / 16) ^ w * (1 - p) ^ w)))) ≤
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
      tvDist (mixedDecodedOutLaw (circT (chainSched d k T m0 m1))
          (detectorsTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
          (faultModelT (chainSched d k T m0 m1))
          (memDemTM (chainSched d k T m0 m1) (chainE d k T m0 m1)
            (chainW d k T m0 m1)).minWeightDecoder d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d k) d) (T := T) (patchZ d k)
                  (patchZ_le_dual_bot d k))
                (star (zeroInput (S := rectSched (chainR d k) d) (T := T) (patchZ d k)
                  (patchZ_le_dual_bot d k))))
              (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) (zeroInput (S := rectSched (chainR d k) d) (T := T)
                (patchZ d k) (patchZ_le_dual_bot d k)))) ≤
        140 * ((k : ℝ) + 1) * ((T : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 /
            (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ min d M * p ^ ((min d M + 1) / 2) *
            (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
          (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  have hp1 : p ≤ 1 := hp.le.trans RotatedMemory.threshold_le_one
  have h1r := one_sub_two_e_delta_sqrt_pos hp0 hp
  have hΔ : (0 : ℝ) < memDelta 4 4 4 := by rw [SurfaceMemory.memDelta_four]; norm_num
  obtain ⟨d₀, hup, hlow⟩ := chain_rounds d k T m0 m1 M hd hk hM hM1 hp0 hp1
  refine ⟨d₀, fun dec w hw1 hw2 => le_trans ?_ (hlow dec hw1 hw2), ?_⟩
  · have ha0 : 0 ≤ (d.choose w : ℝ) * ((p / 16) ^ w * (1 - p) ^ w) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (pow_nonneg (by linarith) w))
    have h := frac_le_one_sub_pow ha0 (choose_mul_depol_le_one hw1.le hp0 hp1) (T - m1 1)
    rw [mul_comm 2, ← div_div]
    exact div_le_div_of_nonneg_right h (by norm_num)
  · refine (hup (zeroInput_mem (S := rectSched (chainR d k) d) (T := T) _ _)
      (zeroInput_norm _ _) hp).trans ?_
    gcongr
    exact card_mech_chainT_le d k T

/-- **The decoded error of `X`-type lattice surgery is linear in the number of rounds.** For the
Hadamard dual of the chain surgery of `k + 1 ≥ 2` distance-`d` rotated surface-code patches with
merge windows of at least `M ≥ 1` rounds, under location-wise depolarizing noise of strength `p`
below threshold, there is one reference syndrome `d₀` for which, on the logical `|+⟩` input, no
decoder is closer to the Born law than `n a / (2 (1 + n a))` with `n = T - m1 1` the number of
rounds after the first merge window and `a = C(d, w) (p/16)^w (1 - p)^w`, `d < 2w ≤ 2d`, while
minimum-weight decoding is within
`140 (k + 1) (T + 1) (d + 1)^2 / (e Δ) · (2 e Δ)^m p^⌈m/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)` with
`m = min(d, M)`. -/
theorem chainX_theta (d k T : ℕ) (m0 m1 : ℕ → ℕ) (M : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hM : Windows k T m0 m1 M) (hM1 : 1 ≤ M) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ dec : Decoder (dem (circHT (chainSched d k T m0 m1))
          (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
          (faultModelHT (chainSched d k T m0 m1))), ∀ {w : ℕ}, d < 2 * w → w ≤ d →
        ((T - m1 1 : ℕ) : ℝ) * ((d.choose w : ℝ) * ((p / 16) ^ w * (1 - p) ^ w)) /
            (2 * (1 + ((T - m1 1 : ℕ) : ℝ) * ((d.choose w : ℝ) * ((p / 16) ^ w * (1 - p) ^ w)))) ≤
          tvDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
              (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
              (faultModelHT (chainSched d k T m0 m1)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d k) d) T)
                (star (plusInput (rectSched (chainR d k) d) T)))
              (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) (plusInput (rectSched (chainR d k) d) T)))) ∧
      tvDist (mixedDecodedOutLaw (circHT (chainSched d k T m0 m1))
          (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
          (faultModelHT (chainSched d k T m0 m1))
          (dem (circHT (chainSched d k T m0 m1))
            (detectorsHTM (chainSched d k T m0 m1) (chainE d k T m0 m1) (chainW d k T m0 m1))
            (faultModelHT (chainSched d k T m0 m1))).minWeightDecoder d₀
              (vecMulVec (plusInput (rectSched (chainR d k) d) T)
                (star (plusInput (rectSched (chainR d k) d) T)))
              (depolWeight (rectSched (chainR d k) d) T p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := T)
              (chainLog d k o)) (plusInput (rectSched (chainR d k) d) T))) ≤
        140 * ((k : ℝ) + 1) * ((T : ℝ) + 1) * ((d : ℝ) + 1) ^ 2 /
            (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ min d M * p ^ ((min d M + 1) / 2) *
            (1 + 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) /
          (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  have hp1 : p ≤ 1 := hp.le.trans RotatedMemory.threshold_le_one
  have h1r := one_sub_two_e_delta_sqrt_pos hp0 hp
  have hΔ : (0 : ℝ) < memDelta 4 4 4 := by rw [SurfaceMemory.memDelta_four]; norm_num
  obtain ⟨d₀, hup, hlow⟩ := chainX_rounds d k T m0 m1 M hd hk hM hM1 hp0 hp1
  refine ⟨d₀, fun dec w hw1 hw2 => le_trans ?_ (hlow dec hw1 hw2), ?_⟩
  · have ha0 : 0 ≤ (d.choose w : ℝ) * ((p / 16) ^ w * (1 - p) ^ w) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (pow_nonneg (by linarith) w))
    have h := frac_le_one_sub_pow ha0 (choose_mul_depol_le_one hw1.le hp0 hp1) (T - m1 1)
    rw [mul_comm 2, ← div_div]
    exact div_le_div_of_nonneg_right h (by norm_num)
  · refine (hup (plusInput_mem (S := rectSched (chainR d k) d) (T := T) _ _)
      plusInput_norm hp).trans ?_
    gcongr
    exact card_mech_chainT_le d k T

end TVChain
