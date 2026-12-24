/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.DepolOptimal

/-!
# Timelike logical errors and lower bounds for every decoder

A readout error of `Z`-check `b` in every round `m0, …, m1` flips both outcomes of every
comparison inside the window, so it triggers no detector except the comparisons at rounds `m0`
and `m1 + 1`. If those are excluded (the check is switched on in round `m0` and off in round
`m1 + 1`, as at a lattice-surgery seam) and an observable reads the check in the window an odd
number of times, these readout errors form a *timelike* logical. Under depolarizing noise, every
decoder fails on it with probability at least `C(L, k) (p/16)^k (1 - p)^k`, `L = m1 - m0 + 1`.

## Main definitions

* `TVExtraction.window T m0 m1`: the rounds `m0, …, m1`.
* `TVExtraction.roZSet S b R`: the readout errors of check `b` in the rounds of `R`.

## Main results

* `TVExtraction.sum_detRow_roZ_window`: a comparison sees the readout errors of a window only at its
  ends.
* `TVExtraction.isLogical_roZSet`: the timelike logical.
* `TVExtraction.tvR_depol_logical_ge`: the lower bound for every decoder and every logical with
  its mechanisms at distinct locations.
* `TVExtraction.tvR_threshold_depol_logical`: the cluster bound for minimum-weight decoding and
  the lower bound for every logical, with one reference syndrome.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction
open MinWeightConverse FTQCLean.Semantics

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]
variable {O : Type} [Fintype O]

/-- The rounds `m0, …, m1`. -/
def window (T m0 m1 : ℕ) : Finset (Fin (T + 1)) :=
  univ.filter fun r => m0 ≤ r.val ∧ r.val ≤ m1

theorem card_window {m0 m1 : ℕ} (hm1 : m1 ≤ T) :
    (window T m0 m1).card = m1 + 1 - m0 := by
  rw [← card_map Fin.valEmbedding, show (window T m0 m1).map Fin.valEmbedding = Icc m0 m1 from ?_,
    Nat.card_Icc]
  ext x
  simp only [window, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Icc]
  exact ⟨fun ⟨r, h, e⟩ => e ▸ h, fun h => ⟨⟨x, by omega⟩, h, rfl⟩⟩

variable (S) in
/-- The readout errors of check `b` in the rounds of `R`. -/
def roZSet (b : Fin S.sh.nZ) (R : Finset (Fin (T + 1))) :
    Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) :=
  R.image fun r => .roZ r b

omit [DecidableEq V] [Fintype V] in
theorem roZ_injective (b : Fin S.sh.nZ) :
    Function.Injective (fun r : Fin (T + 1) => (Mech.roZ r b : Mech V S.sh.nX S.sh.nZ S.sh.W T)) :=
  fun _ _ h => (Mech.roZ.inj h).1

omit [Fintype V] in
theorem card_roZSet (b : Fin S.sh.nZ) (R : Finset (Fin (T + 1))) :
    (roZSet S b R).card = R.card :=
  card_image_of_injective _ (roZ_injective b)

omit [Fintype V] in
/-- The readout errors of a check in the rounds `m0, …, m1` are `m1 + 1 - m0` faults. -/
theorem card_roZSet_window (b : Fin S.sh.nZ) {m0 m1 : ℕ} (hm1 : m1 ≤ T) :
    (roZSet S b (window T m0 m1)).card = m1 + 1 - m0 := by
  rw [card_roZSet, card_window hm1]

omit [Fintype V] in
theorem mechLoc_injOn_roZSet (b : Fin S.sh.nZ) (R : Finset (Fin (T + 1))) :
    Set.InjOn (mechLoc (S := S.sh) (T := T))
      (roZSet S b R : Set (Mech V S.sh.nX S.sh.nZ S.sh.W T)) := by
  intro μ hμ ν hν h
  obtain ⟨a, _, rfl⟩ := mem_image.1 hμ
  obtain ⟨c, _, rfl⟩ := mem_image.1 hν
  simp only [mechLoc, Prod.mk.injEq] at h
  rw [h.1]

theorem window_arith {t m0 m1 : ℕ} (hm : m0 ≤ m1) :
    (if m0 ≤ t ∧ t ≤ m1 then (1 : F2) else 0) +
        (if 0 < t ∧ m0 ≤ t - 1 ∧ t - 1 ≤ m1 then 1 else 0) =
      if t = m0 ∨ t = m1 + 1 then 1 else 0 := by
  by_cases h1 : m0 ≤ t ∧ t ≤ m1 <;> by_cases h2 : 0 < t ∧ m0 ≤ t - 1 ∧ t - 1 ≤ m1 <;>
    by_cases h3 : t = m0 ∨ t = m1 + 1 <;> simp only [h1, h2, h3, ↓reduceIte] <;>
    first | decide | (exfalso; omega)

/-- **A comparison sees the readout errors of a window only at its ends.** The comparison
`(t, b')` flips under the readout errors of check `b` in rounds `m0, …, m1` (`m1 < T`) iff
`b' = b` and `t` is `m0` or `m1 + 1`. -/
theorem sum_detRow_roZ_window (t : Fin (T + 2)) (b b' : Fin S.sh.nZ) {m0 m1 : ℕ} (hm : m0 ≤ m1)
    (hm1 : m1 < T) :
    ∑ r ∈ window T m0 m1, (detRow (t, b') : Fin (circT S).numMeas → F2) (mIdx (Sum.inl (r, b))) =
      if b' = b ∧ (t.val = m0 ∨ t.val = m1 + 1) then 1 else 0 := by
  by_cases hb : b' = b
  · subst hb
    simp only [true_and]
    by_cases ht : t.val ≤ T
    · simp only [detRow, ht, ↓reduceDIte, Pi.add_apply, mZ_apply_inl, and_true]
      rw [sum_add_distrib]
      have e1 : ∑ r ∈ window T m0 m1, (if r = (⟨t.val, by omega⟩ : Fin (T + 1)) then (1 : F2)
          else 0) = if m0 ≤ t.val ∧ t.val ≤ m1 then 1 else 0 := by
        rw [sum_ite_eq']
        simp [window]
      have e2 : ∑ r ∈ window T m0 m1, (if h' : 0 < t.val then
          (mZ ⟨t.val - 1, by omega⟩ b' : Fin (circT S).numMeas → F2) else 0)
            (mIdx (Sum.inl (r, b'))) =
          if 0 < t.val ∧ m0 ≤ t.val - 1 ∧ t.val - 1 ≤ m1 then 1 else 0 := by
        by_cases h0 : 0 < t.val
        · simp only [h0, ↓reduceDIte, mZ_apply_inl, and_true, true_and]
          rw [sum_ite_eq']
          simp [window]
        · simp [h0]
      rw [e1, e2, window_arith hm]
    · have htT : t.val = T + 1 := by omega
      simp only [detRow, ht, ↓reduceDIte, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        mF_apply_inl, smul_zero, sum_const_zero, zero_add, mZ_apply_inl, and_true]
      rw [sum_ite_eq']
      simp only [window, mem_filter, mem_univ, true_and, Fin.val_last]
      split_ifs <;> first | rfl | (exfalso; omega)
  · have h0 : ∀ r : Fin (T + 1),
        (detRow (t, b') : Fin (circT S).numMeas → F2) (mIdx (Sum.inl (r, b))) = 0 := by
      intro r
      simp only [detRow]
      split_ifs <;> simp [mZ_apply_inl, mF_apply_inl, Finset.sum_apply, Ne.symm hb]
    simp only [h0, sum_const_zero, hb, false_and, ↓reduceIte]

/-- **The timelike logical.** If the comparisons of check `b` at rounds `m0` and `m1 + 1`
(`m1 < T`) are excluded and the observable `W o₁` reads check `b` an odd number of times in the
rounds `m0, …, m1`, then the readout errors of `b` in these rounds trigger no detector and flip
`W o₁`. -/
theorem isLogical_roZSet (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o)) (b : Fin S.sh.nZ)
    {m0 m1 : ℕ} (hm : m0 ≤ m1) (hm1 : m1 < T) (hE0 : ∀ t : Fin (T + 2), t.val = m0 → (t, b) ∈ E)
    (hE1 : ∀ t : Fin (T + 2), t.val = m1 + 1 → (t, b) ∈ E) {o₁ : O}
    (ho : ∑ r ∈ window T m0 m1, W o₁ (mIdx (Sum.inl (r, b))) ≠ 0) :
    (memDemTM S E W).IsLogical (F2.indicator (roZSet S b (window T m0 m1))) := by
  refine ⟨funext fun dd => ?_, fun h => ho ?_⟩
  · rw [F2.mulVec_indicator_apply]
    change ∑ μ ∈ roZSet S b (window T m0 m1), detRowE E dd ⬝ᵥ (faultModelT S).flipVec μ = 0
    rw [roZSet, sum_image fun r _ r' _ h => roZ_injective b h]
    simp_rw [flip_roZ (zSupp_detRowE E dd)]
    obtain ⟨t, b'⟩ := dd
    by_cases hE : (t, b') ∈ E
    · simp only [detRowE, hE, ↓reduceIte, Pi.zero_apply, sum_const_zero]
    · simp only [detRowE, hE, ↓reduceIte]
      rw [sum_detRow_roZ_window t b b' hm hm1, ite_eq_right_iff]
      rintro ⟨rfl, h | h⟩
      · exact absurd (hE0 t h) hE
      · exact absurd (hE1 t h) hE
  · have h1 := congrFun h o₁
    rw [F2.mulVec_indicator_apply] at h1
    change ∑ μ ∈ roZSet S b (window T m0 m1), W o₁ ⬝ᵥ (faultModelT S).flipVec μ = 0 at h1
    rwa [roZSet, sum_image fun r _ r' _ h => roZ_injective b h,
      sum_congr rfl fun r _ => flip_roZ (hWz o₁) r b] at h1

variable [DecidableEq O]

/-- **The lower bound for every decoder and every logical.** Let `G` be a nontrivial logical of
the detector error model with its mechanisms at distinct locations. For every decoder and every
reference syndrome `d₀` of the logical `|0⟩` input, under depolarizing noise of strength
`p ∈ [0, 1]`, the decoded law is at least `C(|G|, k) (p/16)^k (1 - p)^k` away from the Born law,
for every `k` with `|G| < 2k ≤ 2|G|`. -/
theorem tvR_depol_logical_ge (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) (dec : Decoder (memDemTM S E W))
    (d₀ : Fin (T + 2) × Fin S.sh.nZ → F2)
    (hz : ∀ d o, d ≠ d₀ → cleanDetObsProb (circT S) (detectorsTM S E W)
      (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
        (star (zeroInput (S := S.sh) (T := T) B hB))) (d, o) = 0)
    {G : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T)}
    (hG : Set.InjOn (mechLoc (S := S.sh) (T := T)) (G : Set (Mech V S.sh.nX S.sh.nZ S.sh.W T)))
    (hlog : (memDemTM S E W).IsLogical (F2.indicator G)) {k : ℕ} (hk : G.card < 2 * k)
    (hkG : k ≤ G.card) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (G.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) ≤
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
  exact le_tvDist_mixedDecodedOutLaw_exclusive _ _ _ dec _ d₀ 0 hdet' hG hlog hk hkG
    (r := p / 16) (p := p) (by positivity) (by linarith) hp0 hp1 (sum_fiber_mechLoc_le hp0)

/-- **Threshold and a lower bound for every decoder under depolarizing noise.** There is one
reference syndrome `d₀` for which both of the following hold.
* Upper bound for minimum-weight decoding: on every input `ψ` of the code, below threshold, the
  decoded law is the Born law of the observables up to the cluster bound
  `|faults| / (e Δ) · (2 e Δ √p)^N / (1 - 2 e Δ √p)`.
* Lower bound for every decoder: on the logical `|0⟩` input under depolarizing noise of strength
  `p ∈ [0, 1]`, the decoded law is at least `C(|G|, k) (p/16)^k (1 - p)^k` away from the Born
  law, for every nontrivial logical `G` with its mechanisms at distinct locations and every `k`
  with `|G| < 2k ≤ 2|G|`. -/
theorem tvR_threshold_depol_logical (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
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
      ∀ (dec' : Decoder (memDemTM S E W)) {G : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T)},
        Set.InjOn (mechLoc (S := S.sh) (T := T)) (G : Set (Mech V S.sh.nX S.sh.nZ S.sh.W T)) →
        (memDemTM S E W).IsLogical (F2.indicator G) → ∀ {k : ℕ}, G.card < 2 * k →
        k ≤ G.card → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (G.card.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) ≤
            tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec' d₀
                (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
                  (star (zeroInput (S := S.sh) (T := T) B hB))) (depolWeight S.sh T p))
              (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (zeroInput (S := S.sh) (T := T) B hB))) := by
  obtain ⟨d₀, hz⟩ := FlatCircuit.cleanDetObsProb_eq_zero_of_isDeterministic (O := O)
    (circT S) measHermitian_circT (detectorsTM S E W) (stateCodeB (S := S.sh) (T := T) ⊥ B hB)
    (detectorsTM_isDeterministic_B ⊥ B hB E W hdet)
    (fun d => isCommutingCheck_of_zSupp (zSupp_detRowE E d))
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_, fun dec' _ hG hlog _ hk hkG _ hp0' hp1' =>
    tvR_depol_logical_ge B hB E W hWz hWX dec' d₀
      (hz (zeroInput_mem (S := S.sh) (T := T) B hB)) hG hlog hk hkG hp0' hp1'⟩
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
