/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.HookLower

/-!
# Lower bounds from hook faults: the `X`-memory

The `X`-basis versions of `FT/CircuitTV/HookLower.lean`, for the Hadamard-conjugated circuit on
the logical `|+⟩` input. The detector error model is the one of the `Z`-memory (`dem_circHT`),
so the hooks and idle faults of one round adding up to a logical bit flip give the same lower
bound for every decoder.

## Main results

* `TVExtraction.tvRH_depol_hooks_ge`: the lower bound for every decoder from hooks and idle
  faults.
* `TVExtraction.tvRH_threshold_depol_hooks`, `TVExtraction.ofSchedX_hook_rounds`: the cluster
  upper bound and the hook lower bound for one reference syndrome.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction MinWeightConverse

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]
variable {O : Type} [Fintype O] [DecidableEq O]

/-- **The lower bound for every decoder from hooks and idle faults, `X`-basis version.** As
`tvR_depol_hooks_ge`, for the Hadamard-conjugated circuit on the logical `|+⟩` input. Let the
hooks `H` and the
idle `X` faults on `Y` of every round have a data error that commutes with the `Z`-checks of every
round and has overlap `v o ≠ 0` with the data region of observable `o`. For every decoder and
every reference syndrome `d₀` of the logical `|0⟩` input, under depolarizing noise of strength
`p ∈ [0, 1]`, the decoded law is at least `(1 - (1 - C(N, k) (p/16)^k (1 - p)^k)^(T+1)) / 2` away
from the Born law, with `N = |H| + |Y|` and `N ≤ 2k ≤ 2N`. -/
theorem tvRH_depol_hooks_ge (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0)
    (dec : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S)))
    (d₀ : Fin (T + 2) × Fin S.sh.nZ → F2)
    (hz : ∀ d o, d ≠ d₀ → cleanDetObsProb (circHT S) (detectorsHTM S E W)
      (vecMulVec (plusInput S.sh T) (star (plusInput S.sh T))) (d, o) = 0)
    (H : Finset (Fin S.sh.nX × Fin S.sh.W)) (Y : Finset V)
    (hxZ : ∀ r r' b, S.hZ r' b ⬝ᵥ (hookVec S r H + F2.indicator Y) = 0)
    {v : O → F2} (hv : v ≠ 0)
    (hWr : ∀ o r, dReg (W o) r.val ⬝ᵥ (hookVec S r H + F2.indicator Y) = v o)
    {k : ℕ} (hk : H.card + Y.card ≤ 2 * k) (hkN : k ≤ H.card + Y.card) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    (1 - (1 - ((H.card + Y.card).choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) / 2 ≤
      tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
          (vecMulVec (plusInput S.sh T) (star (plusInput S.sh T))) (depolWeight S.sh T p))
        (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
          (plusInput S.sh T))) := by
  rw [xBornLaw_plusInput]
  have hdet' : ∀ x, cleanDetObsProb (circHT S) (detectorsHTM S E W)
      (vecMulVec (plusInput S.sh T) (star (plusInput S.sh T))) x =
        if x = (d₀, 0) then 1 else 0 := by
    rintro ⟨d, o⟩
    by_cases hdd : d = d₀
    · subst hdd
      have hsum := sum_cleanDetObsProb_circHT ⊥ B hB (plusInput_mem (S := S.sh) (T := T) B hB) E
        W hWz hWX o
      rw [Finset.sum_eq_single d (fun d' _ hd' => hz d' o hd')
        (fun h => absurd (mem_univ _) h), xBornLaw_plusInput] at hsum
      rw [hsum]
      simp [delta, Prod.ext_iff]
    · rw [hz d o hdd]
      simp [Prod.ext_iff, hdd]
  have hL : ∀ r ∈ (univ : Finset (Fin (T + 1))),
      (dem (circHT S) (detectorsHTM S E W) (faultModelHT S)).L *ᵥ
        F2.indicator (faultSetAt S r H Y) = v := by
    intro r _
    rw [dem_circHT (S := S) E W]
    erw [L_faultSetAt E W hWz r H Y]
    funext o
    exact hWr o r
  have h := le_tvDist_mixedDecodedOutLaw_parity_pow_of_le _ _ _ dec _ d₀ 0 hdet'
    (σ := mechLoc (S := S.sh) (T := T)) (fun r => faultSetAt S r H Y) univ
    (fun r _ => mechLoc_injOn_faultSetAt r H Y) (fun r _ r' _ h => disjoint_faultSetAt h H Y) hv
    (fun r _ => by rw [dem_circHT (S := S) E W]; exact H_faultSetAt E W r H Y (hxZ r)) hL
    (fun r _ => card_faultSetAt r H Y) hk hkN
    (r := p / 16) (p := p) (by positivity) (by linarith) hp0 hp1 (sum_fiber_mechLoc_le hp0)
  rw [card_univ, Fintype.card_fin] at h
  exact h

/-- **The sharp cluster bound and the hook lower bound, `X`-basis version.** As
`tvR_threshold_depol_hooks`, for the Hadamard-conjugated circuit on the logical `|+⟩` input. -/
theorem tvRH_threshold_depol_hooks (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (hsub : S.IsSub) (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {N : ℕ} (hN1 : 1 ≤ N) (hd : (memDemTM S E W).DistGE N)
    {dec : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S))}
    (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin S.sh.nZ → F2,
      (∀ {ψ : (Qb V S.sh T → F2) → ℂ},
        ψ ∈ (stateHCodeB (S := S.sh) (T := T) ⊥ B hB).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ)) ≤
            (Fintype.card (Mech V S.sh.nX S.sh.nZ S.sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ N * p ^ ((N + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S)))
        (H : Finset (Fin S.sh.nX × Fin S.sh.W))
        (Y : Finset V), (∀ r r' b, S.hZ r' b ⬝ᵥ (hookVec S r H + F2.indicator Y) = 0) →
        ∀ {v : O → F2}, v ≠ 0 →
        (∀ o r, dReg (W o) r.val ⬝ᵥ (hookVec S r H + F2.indicator Y) = v o) →
        ∀ {k : ℕ}, H.card + Y.card ≤ 2 * k → k ≤ H.card + Y.card → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (1 - (1 - ((H.card + Y.card).choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) /
              2 ≤
            tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec' d₀
                (vecMulVec (plusInput S.sh T) (star (plusInput S.sh T))) (depolWeight S.sh T p))
              (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (plusInput S.sh T))) := by
  have hdem := dem_circHT (S := S) E W
  obtain ⟨d₀, hz⟩ := FlatCircuit.cleanDetObsProb_eq_zero_of_isDeterministic (O := O)
    (circHT S) measHermitian_circHT (detectorsHTM S E W)
    (stateHCodeB (S := S.sh) (T := T) ⊥ B hB)
    (fun k => (deterministicCheck_hc _ isZInstr_circT (mem_stateHCodeB_hat ⊥ B hB) _).2
      (detectorsTM_isDeterministic_B ⊥ B hB E W hdet k))
    (fun k => (isCommutingCheck_hc _ isZInstr_circT _).2
      (isCommutingCheck_of_zSupp (zSupp_detRowE E k)))
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_,
    fun dec' H Y hxZ _ hv hWr _ hk hkN _ hp0' hp1' =>
    tvRH_depol_hooks_ge B hB E W hWz hWX dec' d₀
      (hz (plusInput_mem (S := S.sh) (T := T) B hB)) H Y hxZ hv hWr hk hkN hp0' hp1'⟩
  have hlaw : cleanObsLaw (circHT S) (detectorsHTM S E W) (vecMulVec ψ (star ψ)) d₀ =
      xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0)) ψ := by
    funext o
    rw [← sum_cleanDetObsProb_circHT ⊥ B hB hψ E W hWz hWX o, cleanObsLaw,
      Finset.sum_eq_single d₀ (fun d _ hd => hz hψ d o hd) (fun h => absurd (mem_univ _) h)]
  rw [← hlaw]
  refine qicCircuit_decoded_tv_le_random_ceil (circHT S) (detectorsHTM S E W)
    (faultModelHT S) hmin.isClusterHalving ?_ (one_le_memDelta _ _ _) ?_ hN1 _ d₀
    (hz hψ) (isProbDist_cleanObsLaw (circHT S) measHermitian_circHT _ hnorm d₀ (hz hψ)) hw hp0 hp
  · rw [hdem]; exact degree_memDemTM_le hsub E hconst W hX hZ
  · rw [hdem]; exact hd

/-- **The sharp threshold and the hook lower bound for the `X`-memory of a fixed schedule.** As
`ofSchedX_rounds`, with one reference syndrome `d₀` that also gives a lower bound on the logical
`|+⟩` input: if the
hooks `H` and the idle faults on `Y` add up to a logical bit flip, then on the logical `|+⟩` input
under depolarizing noise of strength `p ∈ [0, 1]` no decoder is closer to the Born law than
`(1 - (1 - C(N', k) (p/16)^k (1 - p)^k)^(T+1)) / 2`, with `N' = |H| + |Y|` and
`N' ≤ 2k ≤ 2N'`. -/
theorem ofSchedX_hook_rounds (sh : Sched V) (T : ℕ) (zL : V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ a, sh.hX a ⬝ᵥ zL = 0) {D : ℕ}
    (hD : ∀ x : V → F2, (∀ b, sh.hZ b ⬝ᵥ x = 0) → zL ⬝ᵥ x ≠ 0 → D ≤ hammingNorm x) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin sh.nX × Fin sh.W =>
      sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin sh.nZ × Fin sh.W =>
      sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {N : ℕ} (hN1 : 1 ≤ N) (hN : (N - 1) * max 1 (sh.W / 2) < D)
    (H : Finset (Fin sh.nX × Fin sh.W)) (Y : Finset V)
    (hxZ : ∀ b, sh.hZ b ⬝ᵥ (sHookVec sh H + F2.indicator Y) = 0)
    (hxo : zL ⬝ᵥ (sHookVec sh H + F2.indicator Y) ≠ 0)
    {dec : Decoder (dem (circHT (TSched.ofSched sh T))
      (detectorsHTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
      (faultModelHT (TSched.ofSched sh T)))}
    (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin sh.nZ → F2,
      (∀ {ψ : (Qb V sh T → F2) → ℂ},
        ψ ∈ (stateHCodeB (S := sh) (T := T) ⊥ (zSpan sh) (zSpan_le_dual_bot sh)).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V sh.nX sh.nZ sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          tvDist (mixedDecodedOutLaw (circHT (TSched.ofSched sh T))
              (detectorsHTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
              (faultModelHT (TSched.ofSched sh T)) dec d₀
              (vecMulVec ψ (star ψ)) wt)
            (liftIdeal (xBornLaw (fun _ : Unit => dataZ (S := sh) (T := T) zL) ψ)) ≤
            (Fintype.card (Mech V sh.nX sh.nZ sh.W T) : ℝ) /
                (Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) *
              (2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ N * p ^ ((N + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (dem (circHT (TSched.ofSched sh T))
      (detectorsHTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
      (faultModelHT (TSched.ofSched sh T)))) {k : ℕ},
        H.card + Y.card ≤ 2 * k → k ≤ H.card + Y.card → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (1 - (1 - ((H.card + Y.card).choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ (T + 1)) /
              2 ≤
            tvDist (mixedDecodedOutLaw (circHT (TSched.ofSched sh T))
                (detectorsHTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
                (faultModelHT (TSched.ofSched sh T)) dec' d₀
                (vecMulVec (plusInput sh T) (star (plusInput sh T)))
                (depolWeight sh T p))
              (liftIdeal (xBornLaw (fun _ : Unit => dataZ (S := sh) (T := T) zL)
                (plusInput sh T))) := by
  have hdist : (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL).DistGE N :=
    distGE_hook ∅ _ univ (fun _ _ _ => Finset.notMem_empty _)
      (fun _ => ⟨zL, rfl, fun _ a => by rw [dotProduct_comm]; exact hzL a,
        fun x hx hz => hD x (fun b => by
          have h := hx b (mem_univ _)
          erw [ofSched_hZ] at h
          exact h) hz⟩) (fun _ a b _ => by rw [dotProduct_comm]; exact horth a b) hN
  obtain ⟨d₀, hup, hlow⟩ := tvRH_threshold_depol_hooks (S := TSched.ofSched sh T)
    (zSpan sh) (zSpan_le_dual_bot sh) ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩ ∅
    (fun _ _ _ _ => rfl) (fun d _ => detCond_ofSched sh horth d) (fun _ : Unit => obsRow zL)
    (fun _ => zSupp_obsRow zL) (fun _ _ a => by rw [dReg_obsRow]; erw [ofSched_hX]; exact hzL a)
    hX hZ hN1 hdist hmin
  refine ⟨d₀, fun {ψ} hψ hnorm {wt p} hw hp0 hp => ?_, fun dec' k hk hkN p hp0 hp1 => ?_⟩
  · have h := hup hψ hnorm hw hp0 hp
    simp only [dReg_obsRow] at h
    exact h
  · have h := hlow dec' H Y (fun _ _ b => by erw [ofSched_hZ]; exact hxZ b)
      (v := fun _ => zL ⬝ᵥ (sHookVec sh H + F2.indicator Y)) (fun h => hxo (congrFun h ()))
      (fun _ _ => by rw [dReg_obsRow]; rfl) hk hkN hp0 hp1
    simp only [dReg_obsRow] at h
    exact h

end TVExtraction
