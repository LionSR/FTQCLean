/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.ChainTimelike
import FTQCLean.FT.CircuitTV.MemoryConverse

/-!
# The decoded error exponent of lattice surgery

Under depolarizing noise of strength `p`, no decoder of the chain surgery of `k + 1`
distance-`d` surface-code patches (memory for `k = 0`) gets the logical `|0⟩` input closer to its
Born law than `C(d, d/2+1) (p/16)^(d/2+1) (1 - p)^(d/2+1)`. The bound does not decay with the
number of locations of the circuit: it comes from pairing every fault path `E` with
`E ∆ (idle X faults on the first column)` (`FT/ExclusiveDecoderLower.lean`). Below threshold,
minimum-weight decoding reaches `(2 e Δ √p)^d` up to a factor polynomial in `d`. So the decoded
error is `p^Θ(d)` uniformly in `d`: it is at least `(c₁ p)^(d/2+1)` for every decoder and at most
`poly(d) (c₂ p)^(d/2)` for minimum-weight decoding.

## Main results

* `TVChain.chainR_exponent_depol`: **the decoded error exponent of chain lattice surgery**.
* `TVChain.chainR_threshold_optimal_depol`, `TVChain.chainR_two_sided_depol`,
  `TVChain.memoryR_two_sided_depol`: the same bounds with the weight `(1 - p)^L` of a fault path
  of the circuit (`L` the number of locations), for every decoder, for the minimum-weight decoder
  and for memory.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open MinWeightConverse FTQCLean.Semantics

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
          statDist (mixedDecodedOutLaw (circT (chS d k)) (detectorsTM (chS d k) (chE d k) (chW d k))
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
          statDist (mixedDecodedOutLaw (circT (chS d k)) (detectorsTM (chS d k) (chE d k) (chW d k))
              (faultModelT (chS d k)) dec d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d) (patchZ d k)
                  (patchZ_le_dual_bot d k))
                (star (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d) (patchZ d k)
                  (patchZ_le_dual_bot d k))))
              (depolWeight (rectSched (chainR d k) d) (3 * d) p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d)
                (patchZ d k) (patchZ_le_dual_bot d k)))) := by
  have h := chain_window_spacelike d k (3 * d) _ _ (d + 1) hd (windows_ghz d k) (by omega) hp0 hp1
  rwa [min_eq_left (Nat.le_succ d)] at h

/-- The weight `(p/16)^m (1 - p)^L` of `m` faults on the `L` locations of the chain is at most
`(p/16)^m (1 - p)^m`. -/
theorem choose_mul_pow_card_le {d : ℕ} (hd : 1 ≤ d) (k : ℕ) {m : ℕ} (hm : m ≤ 3 * d + 1)
    (c : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (c : ℝ) * ((p / 16) ^ m * (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
        Loc (RQ (chainR d k) d) (rectSched (chainR d k) d))) ≤
      c * ((p / 16) ^ m * (1 - p) ^ m) := by
  have : Nonempty (Loc (RQ (chainR d k) d) (rectSched (chainR d k) d)) :=
    ⟨.inl (⟨0, by change 0 < k * (d + 1) + d; omega⟩, ⟨0, hd⟩)⟩
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by linarith) (by linarith) ?_) (by positivity)) (Nat.cast_nonneg c)
  rw [Fintype.card_prod, Fintype.card_fin]
  exact hm.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)

/-- **Threshold and optimality for chain lattice surgery.** For the chain surgery of `k + 1`
distance-`d` rotated surface-code patches under location-wise depolarizing noise of strength
`p ∈ [0, 1]`, there is one reference syndrome `d₀` for which:
* the minimum-weight decoder reaches, on every input `ψ` of the patches and below threshold, the
  Born law of `Z_j ⊗ Z_{j+1}` and `Z_j` up to `|faults| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`;
* **no decoder** gets the logical `|0⟩` input closer to its Born law than
  `C(d, d/2+1) (p/16)^(d/2+1) (1 - p)^L`.

Below threshold the decoded error therefore decays as `p^Θ(d)`, and no decoder beats the
exponent `d/2 + 1`. -/
theorem chainR_threshold_optimal_depol (d k : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (3 * d) → F2) → ℂ},
        ψ ∈ (patchCode d k (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circT (chS d k)) (detectorsTM (chS d k) (chE d k) (chW d k))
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
        ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) *
            (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
              Loc (RQ (chainR d k) d) (rectSched (chainR d k) d))) ≤
          statDist (mixedDecodedOutLaw (circT (chS d k)) (detectorsTM (chS d k) (chE d k) (chW d k))
              (faultModelT (chS d k)) dec d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d) (patchZ d k)
                  (patchZ_le_dual_bot d k))
                (star (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d) (patchZ d k)
                  (patchZ_le_dual_bot d k))))
              (depolWeight (rectSched (chainR d k) d) (3 * d) p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d)
                (patchZ d k) (patchZ_le_dual_bot d k)))) := by
  obtain ⟨d₀, hup, hlow⟩ := chainR_exponent_depol d k hd hp0 hp1
  exact ⟨d₀, hup, fun dec => (choose_mul_pow_card_le hd k (by omega) _ hp0 hp1).trans (hlow dec)⟩

/-- **The two-sided threshold bound for chain lattice surgery under depolarizing noise.** For the
chain surgery of `k + 1` distance-`d` patches with minimum-weight decoding, under location-wise
depolarizing noise of strength `p`, there is one reference syndrome `d₀` for which:
* on every input `ψ` of the patches, if `p` is below threshold, the decoded law is the Born law
  of `Z_j ⊗ Z_{j+1}` and `Z_j` up to `|faults| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`;
* on the logical `|0⟩` input, the decoded law is at least
  `C(d, ⌊d/2⌋ + 1) (p/16)^(⌊d/2⌋ + 1) (1 - p)^L` away from the Born law (`L` the number of
  locations): the error really is of order `p^(d/2)`, no smaller. -/
theorem chainR_two_sided_depol (d k : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d k) d) (rectSched (chainR d k) d) (3 * d) → F2) → ℂ},
        ψ ∈ (patchCode d k (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circT (chS d k)) (detectorsTM (chS d k) (chE d k) (chW d k))
              (faultModelT (chS d k)) (memDemTM (chS d k) (chE d k) (chW d k)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d k) d) (3 * d) p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d k) d) (rectSched (chainR d k) d).nX
                (rectSched (chainR d k) d).nZ 4 (3 * d)) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) *
          (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
            Loc (RQ (chainR d k) d) (rectSched (chainR d k) d))) ≤
        statDist (mixedDecodedOutLaw (circT (chS d k)) (detectorsTM (chS d k) (chE d k) (chW d k))
            (faultModelT (chS d k)) (memDemTM (chS d k) (chE d k) (chW d k)).minWeightDecoder d₀
            (vecMulVec (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d) (patchZ d k)
                (patchZ_le_dual_bot d k))
              (star (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d) (patchZ d k)
                (patchZ_le_dual_bot d k))))
            (depolWeight (rectSched (chainR d k) d) (3 * d) p))
          (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
            (chainLog d k o)) (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d)
              (patchZ d k) (patchZ_le_dual_bot d k)))) := by
  obtain ⟨d₀, hup, hlow⟩ := chainR_threshold_optimal_depol d k hd hp0 hp1
  exact ⟨d₀, hup, hlow _⟩

/-- **The two-sided threshold bound for surface-code memory under depolarizing noise.** For the
distance-`d` rotated surface-code memory with minimum-weight decoding, under location-wise
depolarizing noise of strength `p`, there is one reference syndrome `d₀` for which:
* on every input `ψ` of the patch, if `p` is below threshold, the decoded law is the Born law of
  logical `Z` up to `|faults| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`;
* on the logical `|0⟩` input, the decoded law is at least
  `C(d, ⌊d/2⌋ + 1) (p/16)^(⌊d/2⌋ + 1) (1 - p)^L` away from the Born law (`L` the number of
  locations): the error really is of order `p^(d/2)`, no smaller. -/
theorem memoryR_two_sided_depol (d : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d 0) d).nZ → F2,
      (∀ {ψ : (Qb (RQ (chainR d 0) d) (rectSched (chainR d 0) d) (3 * d) → F2) → ℂ},
        ψ ∈ (patchCode d 0 (3 * d)).codeSpace → star ψ ⬝ᵥ ψ = 1 →
          p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circT (memS d)) (detectorsTM (memS d) (memE d) (memW d))
              (faultModelT (memS d)) (memDemTM (memS d) (memE d) (memW d)).minWeightDecoder d₀
              (vecMulVec ψ (star ψ)) (depolWeight (rectSched (chainR d 0) d) (3 * d) p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := 3 * d)
              (chainLog d 0 o)) ψ)) ≤
            (Fintype.card (Mech (RQ (chainR d 0) d) (rectSched (chainR d 0) d).nX
                (rectSched (chainR d 0) d).nZ 4 (3 * d)) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p)) ∧
      ((d.choose (d / 2 + 1) : ℕ) : ℝ) * ((p / 16) ^ (d / 2 + 1) *
          (1 - p) ^ Fintype.card (Fin (3 * d + 1) ×
            Loc (RQ (chainR d 0) d) (rectSched (chainR d 0) d))) ≤
        statDist (mixedDecodedOutLaw (circT (memS d)) (detectorsTM (memS d) (memE d) (memW d))
            (faultModelT (memS d)) (memDemTM (memS d) (memE d) (memW d)).minWeightDecoder d₀
            (vecMulVec (zeroInput (S := rectSched (chainR d 0) d) (T := 3 * d) (patchZ d 0)
                (patchZ_le_dual_bot d 0))
              (star (zeroInput (S := rectSched (chainR d 0) d) (T := 3 * d) (patchZ d 0)
                (patchZ_le_dual_bot d 0))))
            (depolWeight (rectSched (chainR d 0) d) (3 * d) p))
          (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d 0) d) (T := 3 * d)
            (chainLog d 0 o)) (zeroInput (S := rectSched (chainR d 0) d) (T := 3 * d)
              (patchZ d 0) (patchZ_le_dual_bot d 0)))) :=   chainR_two_sided_depol d 0 hd hp0 hp1

end TVChain
