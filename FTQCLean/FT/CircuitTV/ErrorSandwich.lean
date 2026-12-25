/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.DepolOptimalH

/-!
# The decoded error of lattice surgery is `p^Θ(d)`

On the logical `|0⟩` input of the chain surgery of `k + 1` distance-`d` surface-code patches
(memory for `k = 0`) under depolarizing noise of strength `p` below threshold:

* every decoder is at least `(p (1 - p) / 16)^(d/2+1)` away from the Born law;
* the minimum-weight decoder is at most
  `420 (k + 1) (d + 1)^3 / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)` away.

Both bounds are explicit and hold for every `d ≥ 1`. The decoded error decays exponentially in
`d`, at rate between `√(p (1 - p) / 16)` and `2 e Δ √p` per unit of distance, and no decoder
decays faster. The same holds for the logical `|+⟩` input of the `X`-type surgery.

## Main results

* `TVChain.chainR_error_sandwich`: the sandwich for chain surgery and memory.
* `TVChain.chainXR_error_sandwich`: the sandwich for `X`-type chain surgery and `X`-basis memory.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect TVRowCut
open MinWeightConverse FTQCLean.Semantics

namespace TVChain

theorem one_sub_two_e_delta_sqrt_pos {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    0 < 1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p := by
  have hΔ : (0 : ℝ) < memDelta 4 4 4 := by rw [SurfaceMemory.memDelta_four]; norm_num
  have hA : 0 < 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) := by positivity
  have hs : Real.sqrt p < (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ))⁻¹ := by
    have := Real.sqrt_lt_sqrt hp0 hp
    rwa [Real.sqrt_inv, Real.sqrt_sq hA.le] at this
  have : 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p < 1 :=
    calc 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p
        < 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ))⁻¹ :=
          mul_lt_mul_of_pos_left hs hA
      _ = 1 := mul_inv_cancel₀ hA.ne'
  linarith

/-- `(p (1 - p) / 16)^m ≤ C(d, m) (p/16)^m (1 - p)^m` for `1 ≤ m ≤ d`. -/
theorem pow_le_choose_mul {d m : ℕ} (hm : m ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (p * (1 - p) / 16) ^ m ≤ ((d.choose m : ℕ) : ℝ) * ((p / 16) ^ m * (1 - p) ^ m) := by
  rw [← mul_pow, show p / 16 * (1 - p) = p * (1 - p) / 16 by ring]
  have h1 : (1 : ℝ) ≤ ((d.choose m : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have h0 : 0 ≤ (p * (1 - p) / 16) ^ m := pow_nonneg (by nlinarith) _
  nlinarith

/-- **The decoded error of chain lattice surgery is `p^Θ(d)`.** For the chain surgery of `k + 1`
distance-`d` rotated surface-code patches (memory for `k = 0`) under location-wise depolarizing
noise of strength `p` below threshold, there is a reference syndrome `d₀` for which, on the
logical `|0⟩` input:
* every decoder is at least `(p (1 - p) / 16)^(d/2+1)` away from the Born law;
* the minimum-weight decoder is at most
  `420 (k + 1) (d + 1)^3 / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)` away. -/
theorem chainR_error_sandwich (d k : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ dec : Decoder (memDemTM (chS d k) (chE d k) (chW d k)),
        (p * (1 - p) / 16) ^ (d / 2 + 1) ≤
          statDist (mixedDecodedOutLaw (circT (chS d k)) (detectorsTM (chS d k) (chE d k) (chW d k))
              (faultModelT (chS d k)) dec d₀
              (vecMulVec (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d) (patchZ d k)
                  (patchZ_le_dual_bot d k))
                (star (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d) (patchZ d k)
                  (patchZ_le_dual_bot d k))))
              (depolWeight (rectSched (chainR d k) d) (3 * d) p))
            (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d)
                (patchZ d k) (patchZ_le_dual_bot d k))))) ∧
      statDist (mixedDecodedOutLaw (circT (chS d k)) (detectorsTM (chS d k) (chE d k) (chW d k))
          (faultModelT (chS d k)) (memDemTM (chS d k) (chE d k) (chW d k)).minWeightDecoder d₀
          (vecMulVec (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d) (patchZ d k)
              (patchZ_le_dual_bot d k))
            (star (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d) (patchZ d k)
              (patchZ_le_dual_bot d k))))
          (depolWeight (rectSched (chainR d k) d) (3 * d) p))
        (liftIdeal (zBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
          (chainLog d k o)) (zeroInput (S := rectSched (chainR d k) d) (T := 3 * d)
            (patchZ d k) (patchZ_le_dual_bot d k)))) ≤
        420 * ((k : ℝ) + 1) * ((d : ℝ) + 1) ^ 3 / (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
          (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  have hp1 : p ≤ 1 := hp.le.trans RotatedMemory.threshold_le_one
  have h1r := one_sub_two_e_delta_sqrt_pos hp0 hp
  have hΔ : (0 : ℝ) < memDelta 4 4 4 := by rw [SurfaceMemory.memDelta_four]; norm_num
  obtain ⟨d₀, hup, hlow⟩ := chainR_exponent_depol d k hd hp0 hp1
  refine ⟨d₀, fun dec => (pow_le_choose_mul (by omega) hp0 hp1).trans (hlow dec), ?_⟩
  refine (hup (zeroInput_mem (S := rectSched (chainR d k) d) (T := 3 * d) _ _)
    (zeroInput_norm _ _) hp).trans ?_
  gcongr
  exact card_mech_chain_le d k

/-- **The decoded error of `X`-type chain lattice surgery is `p^Θ(d)`.** The Hadamard dual of
`chainR_error_sandwich`, on the logical `|+⟩` input. -/
theorem chainXR_error_sandwich (d k : ℕ) (hd : 1 ≤ d) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (3 * d + 2) × Fin (rectSched (chainR d k) d).nZ → F2,
      (∀ dec : Decoder (chDemH d k),
        (p * (1 - p) / 16) ^ (d / 2 + 1) ≤
          statDist (mixedDecodedOutLaw (circHT (chS d k))
              (detectorsHTM (chS d k) (chE d k) (chW d k)) (faultModelHT (chS d k)) dec d₀
              (vecMulVec (plusInput (rectSched (chainR d k) d) (3 * d))
                (star (plusInput (rectSched (chainR d k) d) (3 * d))))
              (depolWeight (rectSched (chainR d k) d) (3 * d) p))
            (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
              (chainLog d k o)) (plusInput (rectSched (chainR d k) d) (3 * d))))) ∧
      statDist (mixedDecodedOutLaw (circHT (chS d k))
          (detectorsHTM (chS d k) (chE d k) (chW d k)) (faultModelHT (chS d k))
          (chDemH d k).minWeightDecoder d₀
          (vecMulVec (plusInput (rectSched (chainR d k) d) (3 * d))
            (star (plusInput (rectSched (chainR d k) d) (3 * d))))
          (depolWeight (rectSched (chainR d k) d) (3 * d) p))
        (liftIdeal (xBornLaw (fun o => dataZ (S := rectSched (chainR d k) d) (T := 3 * d)
          (chainLog d k o)) (plusInput (rectSched (chainR d k) d) (3 * d)))) ≤
        420 * ((k : ℝ) + 1) * ((d : ℝ) + 1) ^ 3 / (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
          (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  have hp1 : p ≤ 1 := hp.le.trans RotatedMemory.threshold_le_one
  have h1r := one_sub_two_e_delta_sqrt_pos hp0 hp
  have hΔ : (0 : ℝ) < memDelta 4 4 4 := by rw [SurfaceMemory.memDelta_four]; norm_num
  obtain ⟨d₀, hup, hlow⟩ := chainXR_exponent_depol d k hd hp0 hp1
  refine ⟨d₀, fun dec => (pow_le_choose_mul (by omega) hp0 hp1).trans (hlow dec), ?_⟩
  refine (hup (plusInput_mem (S := rectSched (chainR d k) d) (T := 3 * d) _ _)
    plusInput_norm hp).trans ?_
  gcongr
  exact card_mech_chain_le d k

end TVChain
