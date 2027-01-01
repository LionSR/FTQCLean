/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.KickMemoryMean

/-!
# The memory with coherent kicks: the scale chosen from the size of the code

`field_kick_memory_mean` holds at a scale `K` of the top boxes with `R^K ≤ L`. Here `K` is chosen
from `L`, which gives a bound that decays as a power of `L` in the exponent.

* `exists_scale`: a scale `K` with `L / (5000 · 128^20) ≤ 128^(20 K)`.
* `field_kick_memory_scaled`: **for every `L ≥ 5000 · 128^19` there is one machine such that for
  the field of `gaussian_memory` with coherent kicks the state averaged over the field has trace
  distance at most `(#locations + 18 (T + 1) L²) exp(-(A / (2 β^19)) (L / (5000 · 128^20))^κ)`,
  `κ = log₁₂₈ β`**, to the encoded state.
-/

open Finset Matrix MeasureTheory

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot)

/-- **The choice of the scale.** -/
theorem exists_scale {L : ℕ} (hL : 5000 * 128 ^ 19 ≤ L) :
    ∃ Kt m : ℕ, m + 1 = 20 * Kt ∧ 5000 * 128 ^ m ≤ L ∧ boxRatio ^ Kt ≤ L ∧
      (L : ℝ) / (5000 * 128 ^ 20) ≤ (128 : ℝ) ^ (20 * Kt) := by
  set n := Nat.log 128 (L / 5000) with hn
  have hpos : L / 5000 ≠ 0 := by omega
  have h1 : 128 ^ n ≤ L / 5000 := Nat.pow_log_le_self _ hpos
  have h2 : L / 5000 < 128 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h19 : 19 ≤ n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  set Kt := (n + 1) / 20
  have hKt : 1 ≤ Kt := by omega
  have hK20 : 20 * Kt ≤ n + 1 := Nat.mul_div_le (n + 1) 20
  have hK20' : n + 1 < 20 * Kt + 20 := by omega
  refine ⟨Kt, 20 * Kt - 1, by omega, ?_, ?_, ?_⟩
  · have : 128 ^ (20 * Kt - 1) ≤ 128 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have h3 : boxRatio ^ Kt = 128 * 128 ^ (20 * Kt - 1) := by
      rw [boxRatio, ← pow_mul, ← pow_succ']
      congr 1
      omega
    have : 128 ^ (20 * Kt - 1) ≤ 128 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [h3]
    omega
  · have h4 : L < 5000 * 128 ^ 20 * 128 ^ (20 * Kt) := by
      have h5 : 128 ^ (n + 1) ≤ 128 ^ (20 * Kt + 20) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h6 : 128 ^ (20 * Kt + 20) = 128 ^ 20 * 128 ^ (20 * Kt) := by rw [pow_add, mul_comm]
      have h7 := Nat.lt_mul_div_succ L (by norm_num : 0 < 5000)
      have h8 : 5000 * (L / 5000 + 1) ≤ 5000 * 128 ^ (n + 1) := Nat.mul_le_mul_left _ (by omega)
      calc L < 5000 * (L / 5000 + 1) := h7
        _ ≤ 5000 * 128 ^ (n + 1) := h8
        _ ≤ 5000 * 128 ^ (20 * Kt + 20) := Nat.mul_le_mul_left _ h5
        _ = _ := by rw [h6, mul_assoc]
    rw [div_le_iff₀ (by positivity)]
    have : (L : ℝ) < 5000 * 128 ^ 20 * 128 ^ (20 * Kt) := by exact_mod_cast h4
    linarith

/-- `β^(20 K) ≥ (L / (5000 · 128^20))^(log₁₂₈ β)` for the scale of `exists_scale`. -/
theorem pow_scale_ge {β X : ℝ} (hβ : 1 < β) (hX : 0 ≤ X) {Kt : ℕ}
    (h : X ≤ (128 : ℝ) ^ (20 * Kt)) : X ^ Real.logb 128 β ≤ β ^ (20 * Kt) := by
  have hκ : 0 ≤ Real.logb 128 β := Real.logb_nonneg (by norm_num) hβ.le
  have hb : (128 : ℝ) ^ Real.logb 128 β = β := Real.rpow_logb (by norm_num) (by norm_num)
    (by linarith)
  calc X ^ Real.logb 128 β ≤ ((128 : ℝ) ^ (20 * Kt)) ^ Real.logb 128 β :=
        Real.rpow_le_rpow hX h hκ
    _ = β ^ (20 * Kt) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul
          (by norm_num), hb, Real.rpow_natCast]

/-- The arithmetic of the final bound. -/
theorem bound_arith {a b A β Y : ℝ} {Kt : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (hβ : 1 < β)
    (hY : Y ≤ β ^ (20 * Kt)) :
    a * Real.exp (-(A * β ^ (20 * Kt + 1))) +
        18 * (b * Real.exp (-(A / (2 * β ^ 19)) * (β ^ 20) ^ Kt)) ≤
      (a + 18 * b) * Real.exp (-(A / (2 * β ^ 19)) * Y) := by
  set c := A / (2 * β ^ 19)
  have hβ19 : 1 ≤ 2 * β ^ 19 := by have := one_le_pow₀ (n := 19) hβ.le; linarith
  have hcA : c ≤ A := div_le_self hA hβ19
  have hc0 : 0 ≤ c := by positivity
  have e1 : Real.exp (-(A * β ^ (20 * Kt + 1))) ≤ Real.exp (-c * Y) := by
    refine Real.exp_le_exp.2 ?_
    have h3 : β ^ (20 * Kt) ≤ β ^ (20 * Kt + 1) := pow_le_pow_right₀ hβ.le (Nat.le_succ _)
    have h4 : 0 ≤ β ^ (20 * Kt) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hY hc0, mul_le_mul_of_nonneg_left h3 hA,
      mul_le_mul_of_nonneg_right hcA h4]
  have e2 : Real.exp (-c * (β ^ 20) ^ Kt) ≤ Real.exp (-c * Y) := by
    refine Real.exp_le_exp.2 ?_
    rw [← pow_mul]
    nlinarith [mul_le_mul_of_nonneg_left hY hc0]
  calc a * Real.exp (-(A * β ^ (20 * Kt + 1))) + 18 * (b * Real.exp (-c * (β ^ 20) ^ Kt))
      ≤ a * Real.exp (-c * Y) + 18 * (b * Real.exp (-c * Y)) := by gcongr
    _ = _ := by ring

open ScaleWeights in
/-- **The memory with coherent kicks of a long-range correlated Gaussian field.** For every
`L ≥ 5000 · 128^19` there is one machine (the machine of `period_memory`, with at most
`2 (log₂ L)²` bits for every site and latency at most `L`) such that the following holds for every
number `T` of rounds and every field of `gaussian_memory` with any `δ > 0`. For every value `x` of
the field the noise of the circuit is a `ForcedPeriodNoise` with the forced slots `|φ| > η` and the
rate `q` elsewhere, and the entries of the state are measurable in `x`. Under the conditions of
`field_kick_memory` on the constants, the state averaged over the field has trace distance at most
`(#locations + 18 (T + 1) L²) exp(-(A / (2 β^19)) (L / (5000 · 128^20))^κ)`, `κ = log₁₂₈ β`, to
the encoded state. With `β = min(128^δ, 2^(1/20))`, `κ = min(δ, 1/140)`. -/
theorem field_kick_memory_scaled {L : ℕ} [NeZero L] (hL : 5000 * 128 ^ 19 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (T J : ℕ) (K : ScaleWeights L T J) {lam lam₀ δ θ R η A β τ q : ℝ},
        θ ^ 2 = (128 : ℝ) ^ (-δ) → 0 < θ → θ < 1 → 0 ≤ lam → lam ≤ lam₀ → 0 ≤ R →
        lam₀ * R / (1 - θ) ≤ η → 0 ≤ A → 1 < β → β ^ 20 ≤ 2 → β * θ ^ 2 ≤ 1 →
        2 * (A + 92 + 42 / (β - 1)) ≤ R ^ 2 → 0 < τ → τ ≤ 1 → 0 ≤ q →
        (1 + q) ^ (boxRatio ^ 3) - 1 ≤ Real.exp (-A) →
        4 * 2 ^ 308 * boxConst τ ≤ Real.exp (A / 2) →
        ∀ (E : Type) [Fintype E] [DecidableEq E]
          (N : (x : Var L T J → ℝ) → (t : Fin T) →
            ForcedPeriodNoise L E q (K.forcedSlots lam δ η x t)),
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace,
        star ψ ⬝ᵥ ψ = 1 → ∀ e : E → ℂ, star e ⬝ᵥ e = 1 →
        (∀ i j, AEStronglyMeasurable (fun x => periodState M ℓ (fun t => (N x t).U)
          (fun t => (N x t).D) ψ e i j) (fieldLaw L T J)) →
        traceDistance (vecMulVec ψ (star ψ)) (meanMatrix (fieldLaw L T J) fun x =>
          periodState M ℓ (fun t => (N x t).U) (fun t => (N x t).D) ψ e) ≤
          (Fintype.card (Fin T × Slot L) + 18 * ((T + 1) * (L : ℝ) ^ 2)) *
            Real.exp (-(A / (2 * β ^ 19)) *
              ((L : ℝ) / (5000 * 128 ^ 20)) ^ Real.logb 128 β) := by
  obtain ⟨Kt, m, hm, h5000, hK, hX⟩ := exists_scale hL
  refine ⟨PlaneState m, inferInstance, planeSweeper m, 2000 * 128 ^ m + 30,
    card_planeState_le h5000, by have := Nat.one_le_pow m 128 (by norm_num); omega,
    fun T J K lam lam₀ δ θ R η A β τ q hθ hθ0 hθ1 hlam hlam₀ hR0 hη hA hβ hβ20 hθβ hR hτ0 hτ1 hq
      hqA hC E _ _ N ψ hψ hψ1 e he hmeas => ?_⟩
  have h := field_kick_memory_mean K (le_trans (by norm_num) hL) hm h5000 hK hθ hθ0 hθ1 hlam
    hlam₀ hR0 hη hA hβ hβ20 hθβ hR hτ0 hτ1 hq hqA hC N hψ hψ1 e he hmeas
  refine h.trans (bound_arith (Nat.cast_nonneg _) (by positivity) hA hβ
    (pow_scale_ge hβ (by positivity) hX))

end LocalDecoder.Sweep.Circuit
