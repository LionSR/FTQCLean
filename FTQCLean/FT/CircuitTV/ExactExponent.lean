/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.SharpEven

/-!
# The circuit distance sets the exact error exponent

For a time-varying `Z`-check extraction schedule whose detector error model has distance exactly
`N`, attained by a logical with its mechanisms at distinct locations, the decoded error is
`Θ(p^⌈N/2⌉)`: the minimum-weight decoder reaches the sharp cluster bound
(`TVExtraction.tvR_threshold_depol_logical_ceil`), and the logical gives the lower bound for every
decoder (at a tie `N = 2k` with the factor `1/2`, `TVExtraction.tvR_threshold_depol_logical_tie`).

## Main results

* `TVExtraction.tvR_exact_exponent`: **the exact exponent for `Z`-type extraction**.
* `TVExtraction.tvRH_exact_exponent`: the Hadamard dual.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction
open MinWeightConverse FTQCLean.Semantics

namespace TVExtraction

variable {V : Type} {T : ℕ} {S : TSched V T} [DecidableEq V] [Fintype V]
variable {O : Type} [Fintype O] [DecidableEq O]

/-- **The circuit distance sets the exact error exponent.** Let the detector error model have
distance at least `N` and let `G` be a nontrivial logical with `|G| = N` and its mechanisms at
distinct locations, so that the circuit distance is exactly `N`. There is one reference syndrome
`d₀` for which the minimum-weight decoder reaches, on every input of the code and below threshold,
the Born law up to `|faults| / (e Δ) · (2 e Δ)^N p^⌈N/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`, and **no
decoder** gets the logical `|0⟩` input closer to its Born law than
`C(N, ⌈N/2⌉) (p/16)^⌈N/2⌉ (1 - p)^⌈N/2⌉ / 2` under depolarizing noise. The decoded error is
`Θ(p^⌈N/2⌉)`. -/
theorem tvR_exact_exponent (B : LinearCode F2 V) (hB : B ≤ (⊥ : LinearCode F2 V).dual)
    (hsub : S.IsSub) (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) (hconst : ∀ d ∉ E, ConstAt S d)
    (hdet : ∀ d ∉ E, DetCond B.dual (detRow d : Fin (circT S).numMeas → F2))
    (W : O → Fin (circT S).numMeas → F2) (hWz : ∀ o, ZSupp (W o))
    (hWX : ∀ o r a, S.hX r a ⬝ᵥ dReg (W o) r.val = 0) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nX × Fin S.sh.W =>
      S.sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin S.sh.nZ × Fin S.sh.W =>
      S.sh.sZ p.1 p.2 = some q).card ≤ cZ)
    {N : ℕ} (hN1 : 1 ≤ N) (hd : (memDemTM S E W).DistGE N)
    {dec : Decoder (memDemTM S E W)} (hmin : dec.IsMinWeight)
    {G : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T)}
    (hG : Set.InjOn (mechLoc (S := S.sh) (T := T)) (G : Set (Mech V S.sh.nX S.sh.nZ S.sh.W T)))
    (hlog : (memDemTM S E W).IsLogical (F2.indicator G)) (hcard : G.card = N) :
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
              (2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) ^ N * p ^ ((N + 1) / 2) *
                (1 + 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ)) /
              (1 - 2 * Real.exp 1 * (memDelta S.sh.W cX cZ : ℝ) * Real.sqrt p)) ∧
      ∀ (dec' : Decoder (memDemTM S E W)) {p : ℝ}, 0 ≤ p → p ≤ 1 →
          ((N.choose ((N + 1) / 2) : ℕ) : ℝ) *
              ((p / 16) ^ ((N + 1) / 2) * (1 - p) ^ ((N + 1) / 2)) / 2 ≤
            tvDist (mixedDecodedOutLaw (circT S) (detectorsTM S E W) (faultModelT S) dec' d₀
                (vecMulVec (zeroInput (S := S.sh) (T := T) B hB)
                  (star (zeroInput (S := S.sh) (T := T) B hB))) (depolWeight S.sh T p))
              (liftIdeal (zBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (zeroInput (S := S.sh) (T := T) B hB))) := by
  rcases Nat.mod_two_eq_zero_or_one N with he | ho
  · obtain ⟨d₀, hup, hlow⟩ := tvR_threshold_depol_logical_tie B hB hsub E hconst hdet W hWz hWX
      hX hZ hN1 hd hmin
    refine ⟨d₀, hup, fun dec' p hp0 hp1 => ?_⟩
    have h := hlow dec' hG hlog (k := N / 2) (by omega) hp0 hp1
    rw [hcard] at h
    rwa [show (N + 1) / 2 = N / 2 by omega]
  · obtain ⟨d₀, hup, hlow⟩ := tvR_threshold_depol_logical_ceil B hB hsub E hconst hdet W hWz hWX
      hX hZ hN1 hd hmin
    refine ⟨d₀, hup, fun dec' p hp0 hp1 => le_trans ?_ (hlow dec' hG hlog (k := (N + 1) / 2)
      (by omega) (by omega) hp0 hp1)⟩
    rw [hcard]
    have h0 : (0 : ℝ) ≤ 1 - p := by linarith
    have := mul_nonneg (Nat.cast_nonneg (N.choose ((N + 1) / 2)) : (0 : ℝ) ≤ _)
      (mul_nonneg (pow_nonneg (div_nonneg hp0 (by norm_num : (0 : ℝ) ≤ 16)) ((N + 1) / 2))
        (pow_nonneg h0 ((N + 1) / 2)))
    linarith

/-- **The circuit distance sets the exact error exponent.** Let the detector error model have
distance at least `N` and let `G` be a nontrivial logical with `|G| = N` and its mechanisms at
distinct locations, so that the circuit distance is exactly `N`. There is one reference syndrome
`d₀` for which the minimum-weight decoder reaches, on every input of the code and below threshold,
the Born law up to `|faults| / (e Δ) · (2 e Δ)^N p^⌈N/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`, and **no
decoder** gets the logical `|+⟩` input closer to its Born law than
`C(N, ⌈N/2⌉) (p/16)^⌈N/2⌉ (1 - p)^⌈N/2⌉ / 2` under depolarizing noise. The decoded error is
`Θ(p^⌈N/2⌉)`. -/
theorem tvRH_exact_exponent (B : LinearCode F2 V)
    (hB : B ≤ (⊥ : LinearCode F2 V).dual)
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
    (hmin : dec.IsMinWeight)
    {G : Finset (Mech V S.sh.nX S.sh.nZ S.sh.W T)}
    (hG : Set.InjOn (mechLoc (S := S.sh) (T := T)) (G : Set (Mech V S.sh.nX S.sh.nZ S.sh.W T)))
    (hlog : (memDemTM S E W).IsLogical (F2.indicator G)) (hcard : G.card = N) :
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
      ∀ (dec' : Decoder (dem (circHT S) (detectorsHTM S E W) (faultModelHT S))) {p : ℝ}, 0 ≤ p →
        p ≤ 1 →
          ((N.choose ((N + 1) / 2) : ℕ) : ℝ) *
              ((p / 16) ^ ((N + 1) / 2) * (1 - p) ^ ((N + 1) / 2)) / 2 ≤
            tvDist (mixedDecodedOutLaw (circHT S) (detectorsHTM S E W) (faultModelHT S) dec' d₀
                (vecMulVec (plusInput S.sh T)
                  (star (plusInput S.sh T))) (depolWeight S.sh T p))
              (liftIdeal (xBornLaw (fun o => dataZ (S := S.sh) (T := T) (dReg (W o) 0))
                (plusInput S.sh T))) := by
  rcases Nat.mod_two_eq_zero_or_one N with he | ho
  · obtain ⟨d₀, hup, hlow⟩ := tvRH_threshold_depol_logical_tie B hB hsub E hconst hdet W hWz hWX
      hX hZ hN1 hd hmin
    refine ⟨d₀, hup, fun dec' p hp0 hp1 => ?_⟩
    have h := hlow dec' hG hlog (k := N / 2) (by omega) hp0 hp1
    rw [hcard] at h
    rwa [show (N + 1) / 2 = N / 2 by omega]
  · obtain ⟨d₀, hup, hlow⟩ := tvRH_threshold_depol_logical_ceil B hB hsub E hconst hdet W hWz hWX
      hX hZ hN1 hd hmin
    refine ⟨d₀, hup, fun dec' p hp0 hp1 => le_trans ?_ (hlow dec' hG hlog (k := (N + 1) / 2)
      (by omega) (by omega) hp0 hp1)⟩
    rw [hcard]
    have h0 : (0 : ℝ) ≤ 1 - p := by linarith
    have := mul_nonneg (Nat.cast_nonneg (N.choose ((N + 1) / 2)) : (0 : ℝ) ≤ _)
      (mul_nonneg (pow_nonneg (div_nonneg hp0 (by norm_num : (0 : ℝ) ≤ 16)) ((N + 1) / 2))
        (pow_nonneg h0 ((N + 1) / 2)))
    linarith

end TVExtraction
