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
* `TVExtraction.tvRH_threshold_depol_hooks`, `TVExtraction.ofSchedX_rounds`: the cluster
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
  have hdet' := cleanDetObsProb_plusInput B hB E W hWz hWX hz
  have hL : ∀ r ∈ (univ : Finset (Fin (T + 1))),
      (dem (circHT S) (detectorsHTM S E W) (faultModelHT S)).L *ᵥ
        F2.indicator (faultSetAt S r H Y) = v := by
    intro r _
    rw [dem_circHT (S := S) E W]
    erw [L_faultSetAt E W hWz r H Y]
    funext o
    exact hWr o r
  have h := le_tvDist_mixedDecodedOutLaw_parity_pow _ _ _ dec _ d₀ 0 hdet'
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
  obtain ⟨d₀, hz, hup⟩ := exists_reference_tvRH_le_ceil ⊥ B hB hsub E hconst hdet W hWz
    hWX hX hZ hN1 hd hmin.isClusterHalving
  exact ⟨d₀, hup,
    fun dec' H Y hxZ _ hv hWr _ hk hkN _ hp0' hp1' =>
    tvRH_depol_hooks_ge B hB E W hWz hWX dec' d₀
      (hz (plusInput_mem (S := S.sh) (T := T) B hB)) H Y hxZ hv hWr hk hkN hp0' hp1'⟩

/-- **The decoded error of an `X`-memory**: `memErr` for the Hadamard-conjugated circuit, whose
readouts are the `X`-parities on the `zL o`. -/
noncomputable def memErrX (sh : Sched V) (T : ℕ) (zL : O → V → F2)
    (dec : Decoder (dem (circHT (TSched.ofSched sh T))
      (detectorsHTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o))
      (faultModelHT (TSched.ofSched sh T))))
    (d₀ : Fin (T + 2) × Fin sh.nZ → F2) (ψ : (Qb V sh T → F2) → ℂ)
    (wt : Finset (Mech V sh.nX sh.nZ sh.W T) → ℝ) : ℝ :=
  tvDist (mixedDecodedOutLaw (circHT (TSched.ofSched sh T))
      (detectorsHTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o))
      (faultModelHT (TSched.ofSched sh T)) dec d₀ (vecMulVec ψ (star ψ)) wt)
    (liftIdeal (xBornLaw (fun o => dataZ (S := sh) (T := T) (zL o)) ψ))

/-- **Threshold and lower bound for the `X`-memory of every CSS code and fixed schedule.** The
Hadamard dual of `ofSched_rounds`: the inputs are the states stabilized by the conjugated checks,
and the lower bound holds on the logical `|+⟩` input. -/
theorem ofSchedX_rounds (sh : Sched V) (T : ℕ) (zL : O → V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ o a, sh.hX a ⬝ᵥ zL o = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin sh.nX × Fin sh.W =>
      sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin sh.nZ × Fin sh.W =>
      sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {D : ℕ} (hD1 : 1 ≤ D)
    (hdist : (memDemTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o)).DistGE D)
    {dec : Decoder (dem (circHT (TSched.ofSched sh T))
      (detectorsHTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o))
      (faultModelHT (TSched.ofSched sh T)))} (hmin : dec.IsMinWeight) :
    ∃ d₀ : Fin (T + 2) × Fin sh.nZ → F2,
      (∀ {ψ : (Qb V sh T → F2) → ℂ},
        ψ ∈ (stateHCodeB (S := sh) (T := T) ⊥ (zSpan sh) (zSpan_le_dual_bot sh)).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {wt : Finset (Mech V sh.nX sh.nZ sh.W T) → ℝ} {p : ℝ},
          IsLocalStochastic wt (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ 2)⁻¹ →
          memErrX sh T zL dec d₀ ψ wt ≤ clusterBound (Fintype.card (Mech V sh.nX sh.nZ sh.W T))
            (memDelta sh.W cX cZ) D p) ∧
      ∀ (dec' : Decoder (dem (circHT (TSched.ofSched sh T))
          (detectorsHTM (TSched.ofSched sh T) ∅ fun o => obsRow (zL o))
          (faultModelHT (TSched.ofSched sh T))))
        (H : Finset (Fin sh.nX × Fin sh.W)) (Y : Finset V),
        (∀ b, sh.hZ b ⬝ᵥ (sHookVec sh H + F2.indicator Y) = 0) →
        ∀ {o₁ : O}, zL o₁ ⬝ᵥ (sHookVec sh H + F2.indicator Y) ≠ 0 →
        ∀ {k : ℕ}, H.card + Y.card ≤ 2 * k → k ≤ H.card + Y.card → ∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
          (1 - (1 - depolTerm (H.card + Y.card) k p) ^ (T + 1)) / 2 ≤
            memErrX sh T zL dec' d₀ (plusInput sh T) (depolWeight sh T p) := by
  obtain ⟨d₀, hup, hlow⟩ := tvRH_threshold_depol_hooks (S := TSched.ofSched sh T)
    (zSpan sh) (zSpan_le_dual_bot sh) ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩ ∅
    (fun _ _ _ _ => rfl) (fun d _ => detCond_ofSched sh horth d) (fun o => obsRow (zL o))
    (fun o => zSupp_obsRow (zL o))
    (fun o _ a => by rw [dReg_obsRow]; erw [ofSched_hX]; exact hzL o a) hX hZ hD1 hdist hmin
  simp only [dReg_obsRow] at hup hlow
  exact ⟨d₀, hup, fun dec' H Y hxZ o₁ hxo _ hk hkN _ hp0 hp1 => hlow dec' H Y (fun _ _ => hxZ)
    (v := fun o => zL o ⬝ᵥ (sHookVec sh H + F2.indicator Y)) (fun h => hxo (congrFun h o₁))
    (fun _ _ => rfl) hk hkN hp0 hp1⟩

end TVExtraction
