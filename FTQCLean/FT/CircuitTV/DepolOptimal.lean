/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.ChainOptimal
import FTQCLean.FT.ExclusiveDecoderLower

/-!
# The decoded error exponent of lattice surgery

Under depolarizing noise of strength `p`, no decoder of the chain surgery of `k + 1`
distance-`d` surface-code patches (memory for `k = 0`) gets the logical `|0⟩` input closer to its
Born law than `C(d, d/2+1) (p/16)^(d/2+1) (1 - p)^(d/2+1)`. Unlike
`FT/CircuitTV/ChainOptimal.lean`, the bound does not decay with the number of locations of the
circuit: it comes from pairing every fault path `E` with `E ∆ (idle X faults on the first
column)` (`FT/ExclusiveDecoderLower.lean`). Below threshold, minimum-weight decoding reaches
`(2 e Δ √p)^d` up to a factor polynomial in `d`. So the decoded error is `p^Θ(d)` uniformly in
`d`: it is at least `(c₁ p)^(d/2+1)` for every decoder and at most `poly(d) (c₂ p)^(d/2)` for
minimum-weight decoding.

## Main results

* `TVExtraction.tvR_depol_any_ge`: the lower bound for every decoder on the logical `|0⟩` input.
* `TVExtraction.tvR_threshold_depol`: the cluster bound and the lower bound, with one reference
  syndrome.
* `TVChain.chainR_exponent_depol`: **the decoded error exponent of chain lattice surgery**.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open MinWeightConverse FTQCLean.Semantics

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]
variable {O : Type} [Fintype O] [DecidableEq O]

omit [Fintype V] in
theorem mechLoc_injOn_idleSet (X : Finset V) :
    Set.InjOn (mechLoc (S := S.sh) (T := T))
      (idleSet S X : Set (Mech V S.sh.nX S.sh.nZ S.sh.W T)) := by
  intro μ hμ ν hν h
  obtain ⟨a, _, rfl⟩ := mem_image.1 hμ
  obtain ⟨b, _, rfl⟩ := mem_image.1 hν
  simp only [mechLoc, Prod.mk.injEq, Sum.inl.injEq, true_and] at h
  rw [h]

theorem sum_fiber_mechLoc_le {p : ℝ} (hp0 : 0 ≤ p) (l : Fin (T + 1) × Loc V S.sh) :
    ∑ _μ ∈ univ.filter (fun μ : Mech V S.sh.nX S.sh.nZ S.sh.W T => mechLoc μ = l), p / 16 ≤ p := by
  classical
  rw [sum_const, nsmul_eq_mul]
  have h := card_fiber_mechLoc_le (S := S.sh) (T := T) l
  have h' : ((univ.filter fun μ : Mech V S.sh.nX S.sh.nZ S.sh.W T =>
      mechLoc μ = l).card : ℝ) ≤ 16 := by exact_mod_cast h
  calc ((univ.filter fun μ : Mech V S.sh.nX S.sh.nZ S.sh.W T => mechLoc μ = l).card : ℝ) *
        (p / 16) ≤ 16 * (p / 16) := mul_le_mul_of_nonneg_right h' (by positivity)
    _ = p := by ring

/-- **The lower bound for every decoder under depolarizing noise.** Let `X` be a logical `X`
operator (orthogonal to `B`, odd overlap with an observable). For every decoder and every
reference syndrome `d₀` of the logical `|0⟩` input, under depolarizing noise of strength
`p ∈ [0, 1]`, the decoded law is at least `C(|X|, k) (p/16)^k (1 - p)^k` away from the Born law,
for every `k` with `|X| < 2k ≤ 2|X|`. The bound does not depend on the size of the circuit. -/
theorem tvR_depol_any_ge (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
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
    (hkX : k ≤ X.card) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (X.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) ≤
      tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
          (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
            (star (zeroInput (S := S.sh) (T := T) B hB))) (depolWeight S.sh T p))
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
  have hc : (idleSet S X).card = X.card := card_idleSet X
  have hk' : (idleSet S X).card < 2 * k := by rw [hc]; exact hk
  have hkX' : k ≤ (idleSet S X).card := by rw [hc]; exact hkX
  have h := le_tvDist_mixedDecodedOutLaw_exclusive _ _ _ dec _ d₀ 0 hdet'
    (mechLoc_injOn_idleSet X) (isLogical_idleSet B E hdet W hWz hXB ho) hk' hkX'
    (r := p / 16) (p := p) (by positivity) (by linarith) hp0 hp1 (sum_fiber_mechLoc_le hp0)
  erw [hc] at h
  exact h

/-- **Threshold and a lower bound for every decoder under depolarizing noise.** There is one
reference syndrome `d₀` for which both of the following hold.
* Upper bound for minimum-weight decoding: on every input `ψ` of the code, below threshold, the
  decoded law is the Born law of the observables up to the cluster bound
  `|faults| / (e Δ) · (2 e Δ √p)^N / (1 - 2 e Δ √p)`.
* Lower bound for every decoder: on the logical `|0⟩` input under depolarizing noise of strength
  `p ∈ [0, 1]`, the decoded law is at least `C(|X|, k) (p/16)^k (1 - p)^k` away from the Born
  law, for every logical `X` and every `k` with `|X| < 2k ≤ 2|X|`. -/
theorem tvR_threshold_depol (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (hsub : S.IsSub) (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {N : ℕ} (hN1 : 1 ≤ N) (hd : (memDemTM S E W).DistGE N)
    {dec : Decoder (memDemTM S E W)} (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2,
      (∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateCodeB (S := S.sh) (T := T) ⊥ B hB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p) ^ N /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (memDemTM S E W)) {X : Finset V}, F2.indicator X ∈ B.dual →
        ∀ {o₁ : O}, dReg (W o₁) 0 ⬝ᵥ F2.indicator X ≠ 0 → ∀ {k : ℕ}, X.card < 2 * k →
        k ≤ X.card → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (X.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) ≤
            tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec' d₀
                (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
                  (star (zeroInput (S := S.sh) (T := T) B hB))) (depolWeight S.sh T p))
              (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (zeroInput (S := S.sh) (T := T) B hB))) := by
  obtain ⟨d₀, hz⟩ := FlatCircuit.cleanDetObsProb_eq_zero_of_isDeterministic (O := O)
    (circT S) measHermitian_circT (detectorsTM S E W) (stateCodeB (S := S.sh) (T := T) ⊥ B hB)
    (detectorsTM_isDeterministic_B ⊥ B hB E W hdet)
    (fun d => isCommutingCheck_of_zSupp (zSupp_detRowE E d))
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_, fun dec' _ hXB _ ho _ hk hkX _ hp0' hp1' =>
    tvR_depol_any_ge B hB E hdet W hWz hWX dec' d₀
      (hz (zeroInput_mem (S := S.sh) (T := T) B hB)) hXB ho hk hkX hp0' hp1'⟩
  have hlaw : cleanObsLaw (circT S) (detectorsTM S E W) (vecMulVec ψ (star ψ)) d₀ =
      zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ := by
    funext o
    rw [← sum_cleanDetObsProb_circT ⊥ B hB hψ E W hWz hWX o, cleanObsLaw,
      Finset.sum_eq_single d₀ (fun d _ hd => hz hψ d o hd) (fun h => absurd (mem_univ _) h)]
  rw [← hlaw]
  exact qicCircuit_decoded_tv_le_random_of_ldpc (circT S) (detectorsTM S E W) (faultModelT S)
    hmin.isClusterHalving (degree_memDemTM_le hsub E hconst W hX hZ) (one_le_memDelta _ _ _) hd
    hN1 _ d₀ (hz hψ) (isProbDist_cleanObsLaw (circT S) measHermitian_circT _ hnorm d₀ (hz hψ))
    hw hp0 hp

end TVExtraction

namespace TVChain

/-- **The decoded error exponent of chain lattice surgery.** For the chain surgery of `k + 1`
distance-`d` rotated surface-code patches (memory for `k = 0`) under location-wise depolarizing
noise of strength `p ∈ [0, 1]`, there is one reference syndrome `d₀` for which:
* the minimum-weight decoder reaches, on every input `ψ` of the patches and below threshold, the
  Born law of `Z_j ⊗ Z_{j+1}` and `Z_j` up to `|faults| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`;
* **no decoder** gets the logical `|0⟩` input closer to its Born law than
  `C(d, d/2+1) (p/16)^(d/2+1) (1 - p)^(d/2+1)`.

Both bounds are `p^Θ(d)` with constants independent of `d`, up to the polynomial factor
`|faults|` of the upper bound: the decoded error decays exactly exponentially in the distance,
and no decoder improves the exponent beyond `d/2 + 1`. -/
theorem chainR_exponent_depol (d k : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (3 * d) → F2) → ℂ},
        ψ ∈ (patchCode d k (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circT (chS d k)) (detectorsTM (chS d k) (chE d k) (chW d k))
              (faultModelT (chS d k)) (memDemTM (chS d k) (chE d k) (chW d k)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d k) d) (3 * d) p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 (3 * d)) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ∀ dec : Decoder (memDemTM (chS d k) (chE d k) (chW d k)),
        ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) * (1 - p) ^ (d / 2 + 1)) ≤
          tvDist (mixedDecodedOutLaw (circT (chS d k)) (detectorsTM (chS d k) (chE d k) (chW d k))
              (faultModelT (chS d k)) dec d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d) (patchZ d k)
                  (patchZ_le_dual_bot d k))
                (star (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d) (patchZ d k)
                  (patchZ_le_dual_bot d k))))
              (depolWeight (rectSched (chainR d k) d) (3 * d) p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d)
                (patchZ d k) (patchZ_le_dual_bot d k)))) := by
  have hw := isLocalStochastic_depolWeight (S := rectSched (chainR d k) d) (T := 3 * d) hp0 hp1
  have hM := windows_ghz d k
  have hW := chainW_detCond hd hM ⊥ (fun _ _ _ => mem_dual_bot_chain _)
    (fun _ _ => mem_dual_bot_chain _)
  have hdist : (memDemTM (chS d k) (chE d k) (chW d k)).DistGE d := by
    have h := distGE_chainJoint hd hM
    rwa [show min d (d + 1) = d by omega] at h
  have e : (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
      (dReg (S := chS d k) (chW d k o) 0)) = fun o => dataZ (chainLog d k o) :=
    funext fun o => by rw [dReg_chainW_zero hd hM]
  obtain ⟨d₀, hup, hlow⟩ := tvR_threshold_depol (patchZ d k) (patchZ_le_dual_bot d k)
    cut_isSub (chE d k) cut_constAt
    (cut_detCond (patchZ d k).dual fun b hb _ => by
      rw [LinearCode.dual_dual]; exact Submodule.subset_span ⟨b, hb, rfl⟩) _
    (fun o => (hW o).1) (fun o => (hW o).2.2) card_sX_le card_sZ_le hd hdist
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun {ψ} hψ hnorm hp => ?_, fun dec => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    rwa [e] at h
  · have ho : dReg (S := chS d k) (chW d k (.inr 0)) 0 ⬝ᵥ F2.indicator (patchCol d k) ≠ 0 := by
      rw [indicator_patchCol, dReg_chainW_zero hd hM]
      simp only [chainLog, Fin.val_zero, zero_mul]
      rw [zrow_dotProduct_xcolLow (by change 0 < k * (d + 1) + d; omega) (by omega) (by omega)]
      exact one_ne_zero
    have h := hlow dec (X := patchCol d k)
      (by rw [indicator_patchCol]; exact xcolLow_mem_dual_patchZ d k) ho
      (k := d / 2 + 1) (by rw [card_patchCol d k hd]; omega) (by rw [card_patchCol d k hd]; omega)
      hp0 hp1
    rw [e, card_patchCol d k hd] at h
    exact h

end TVChain
