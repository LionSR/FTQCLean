/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.GenericDistance

/-!
# The decoded error of every low-weight CSS memory is `Θ((T + 1) p^⌈D/2⌉)`

For a fixed check schedule with at most three slots per check, a hook taken modulo its check flips
at most one final readout (`finFlip_hook`), so the circuit distance is the code distance `D`
(`distGE_hook`). The generic threshold then gives the upper bound `|faults| p^⌈D/2⌉`, and idle
faults on a minimum-weight logical operator in each round give the lower bound
`(T + 1) a / (2 (1 + (T + 1) a))` with `a = C(D, k) (p/16)^k (1 - p)^k`. With `k = ⌈D/2⌉` for odd
`D`, both are linear in the number of rounds and of order `p^⌈D/2⌉`.

## Main results

* `TVExtraction.ofSched_theta`: the `Z`-memory.
* `TVExtraction.ofSchedX_theta`: the `X`-memory.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction

namespace TVExtraction

variable {V : Type} [DecidableEq V] [Fintype V]

/-- The circuit threshold `(2 e Δ)⁻²` is at most one. -/
theorem threshold_le_one_memDelta (W cX cZ : ℕ) :
    ((2 * Real.exp 1 * (memDelta W cX cZ : ℝ)) ^ 2)⁻¹ ≤ 1 := by
  have hΔ : (1 : ℝ) ≤ memDelta W cX cZ := by exact_mod_cast one_le_memDelta W cX cZ
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h1 : (1 : ℝ) ≤ 2 * Real.exp 1 * (memDelta W cX cZ : ℝ) := by nlinarith
  exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)

/-- Below the circuit threshold, `2 e Δ √p < 1`. -/
theorem one_sub_sqrt_pos_memDelta {W cX cZ : ℕ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta W cX cZ : ℝ)) ^ 2)⁻¹) :
    0 < 1 - 2 * Real.exp 1 * (memDelta W cX cZ : ℝ) * Real.sqrt p := by
  have hΔ : (0 : ℝ) < memDelta W cX cZ := by exact_mod_cast one_le_memDelta W cX cZ
  have hA : 0 < 2 * Real.exp 1 * (memDelta W cX cZ : ℝ) := by positivity
  have hs : Real.sqrt p < (2 * Real.exp 1 * (memDelta W cX cZ : ℝ))⁻¹ := by
    have := Real.sqrt_lt_sqrt hp0 hp
    rwa [Real.sqrt_inv, Real.sqrt_sq hA.le] at this
  have : 2 * Real.exp 1 * (memDelta W cX cZ : ℝ) * Real.sqrt p < 1 :=
    calc 2 * Real.exp 1 * (memDelta W cX cZ : ℝ) * Real.sqrt p
        < 2 * Real.exp 1 * (memDelta W cX cZ : ℝ) * (2 * Real.exp 1 * (memDelta W cX cZ : ℝ))⁻¹ :=
          mul_lt_mul_of_pos_left hs hA
      _ = 1 := mul_inv_cancel₀ hA.ne'
  linarith

/-- With at most three slots per check, `max(1, ⌊W/2⌋) = 1`. -/
theorem max_one_half_of_le_three {W : ℕ} (hW : W ≤ 3) : max 1 (W / 2) = 1 :=
  max_eq_left (by omega)

/-- The lower bound `(1 - (1 - a)^n) / 2` dominates `n a / (2 (1 + n a))`. -/
theorem frac_le_rounds_lower {D k : ℕ} (hk : D < 2 * k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n : ℕ) :
    (n : ℝ) * ((D.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) /
        (2 * (1 + (n : ℝ) * ((D.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)))) ≤
      (1 - (1 - (D.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ n) / 2 := by
  have ha0 : 0 ≤ (D.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (pow_nonneg (by linarith) k))
  have h := TVChain.frac_le_one_sub_pow ha0 (TVChain.choose_mul_depol_le_one hk hp0 hp1) n
  rw [mul_comm 2, ← div_div]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- The one-round depolarizing weight `C(D, k) (p/16)^k (1 - p)^k` is at most `1` if `D ≤ 2k`. -/
theorem choose_mul_depol_le_one_of_le {D k : ℕ} (hk : D ≤ 2 * k) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : (D.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) ≤ 1 := by
  have hc : (D.choose k : ℝ) ≤ 4 ^ k := by
    have h : D.choose k ≤ 4 ^ k :=
      (Nat.choose_le_two_pow D k).trans ((Nat.pow_le_pow_right (by norm_num) hk).trans
        (by rw [pow_mul]; norm_num))
    exact_mod_cast h
  have hq : (p / 16) ^ k * (1 - p) ^ k ≤ (1 / 16) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) (by nlinarith) k
  calc (D.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) ≤ 4 ^ k * (1 / 16) ^ k :=
        mul_le_mul hc hq (by positivity) (by positivity)
    _ = (1 / 4) ^ k := by rw [← mul_pow]; norm_num
    _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

/-- The lower bound `(1 - (1 - a)^n) / 2` dominates `n a / (2 (1 + n a))`, for `D ≤ 2k`. -/
theorem frac_le_rounds_lower_of_le {D k : ℕ} (hk : D ≤ 2 * k) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (n : ℕ) :
    (n : ℝ) * ((D.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) /
        (2 * (1 + (n : ℝ) * ((D.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)))) ≤
      (1 - (1 - (D.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) ^ n) / 2 := by
  have ha0 : 0 ≤ (D.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (pow_nonneg (by linarith) k))
  have h := TVChain.frac_le_one_sub_pow ha0 (choose_mul_depol_le_one_of_le hk hp0 hp1) n
  rw [mul_comm 2, ← div_div]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- **The decoded error of every CSS `Z`-memory with checks of weight at most three is
`Θ((T + 1) p^⌈D/2⌉)`.** Let the checks of the schedule `sh` be orthogonal with at most three slots,
let every qubit lie in at most `cX` `X`-check slots and `cZ` `Z`-check slots, and let `zL` be a
`Z`-logical commuting with the `X`-checks such that every `x` commuting with the `Z`-checks and with
odd overlap with `zL` has weight at least `D ≥ 1`, attained by `X`. Under location-wise depolarizing
noise of strength `p` below threshold, there is one reference syndrome `d₀` for which, on the
logical `|0⟩` input, no decoder is closer to the Born law than `(T + 1) a / (2 (1 + (T + 1) a))`
with `a = C(D, k) (p/16)^k (1 - p)^k` and `D < 2k ≤ 2D`, while minimum-weight decoding is within
`|faults| / (e Δ) · (2 e Δ)^D p^⌈D/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`. -/
theorem ofSched_theta (sh : Sched V) (T : ℕ) (zL : V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ a, sh.hX a ⬝ᵥ zL = 0) {D : ℕ}
    (hD : ∀ x : V → F2, (∀ b, sh.hZ b ⬝ᵥ x = 0) → zL ⬝ᵥ x ≠ 0 → D ≤ hammingNorm x) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin sh.nX × Fin sh.W =>
      sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin sh.nZ × Fin sh.W =>
      sh.sZ p.1 p.2 = some q).card ≤ cZ)
    (hW : sh.W ≤ 3) (hD1 : 1 ≤ D) {X : Finset V} (hXZ : ∀ b, sh.hZ b ⬝ᵥ F2.indicator X = 0)
    (hXo : zL ⬝ᵥ F2.indicator X ≠ 0) (hXc : X.card = D) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin sh.nZ → F2,
      (∀ dec : Decoder (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL),
        ∀ {k : ℕ}, D < 2 * k → k ≤ D →
        ((T + 1 : ℕ) : ℝ) * ((D.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) /
            (2 * (1 + ((T + 1 : ℕ) : ℝ) * ((D.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)))) ≤
          tvDist (mixedDecodedOutLaw (circT (TSched.ofSched sh T))
              (detectorsTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
              (faultModelT (TSched.ofSched sh T)) dec d₀
              (vecMulVec (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh))
                (star (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh))))
              (depolWeight sh T p))
            (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := sh) (T := T) zL)
              (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh))))) ∧
      tvDist (mixedDecodedOutLaw (circT (TSched.ofSched sh T))
          (detectorsTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
          (faultModelT (TSched.ofSched sh T))
          (memDemTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL).minWeightDecoder d₀
          (vecMulVec (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh))
            (star (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh))))
          (depolWeight sh T p))
        (liftIdeal (zBornLaw (fun _ : Unit => dataZ (S := sh) (T := T) zL)
          (zeroInput (S := sh) (T := T) (zSpan sh) (zSpan_le_dual_bot sh)))) ≤
        (Fintype.card (Mech V sh.nX sh.nZ sh.W T) : ℝ) /
            (Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) *
          (2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ D * p ^ ((D + 1) / 2) *
            (1 + 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) /
          (1 - 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ) * Real.sqrt p) := by
  have hp1 : p ≤ 1 := hp.le.trans (threshold_le_one_memDelta _ _ _)
  have hN : (D - 1) * max 1 (sh.W / 2) < D := by rw [max_one_half_of_le_three hW]; omega
  obtain ⟨d₀, hup, hlow⟩ := ofSched_rounds sh T zL horth hzL hD hX hZ hD1 hN
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun dec k hk hkD => ?_, hup (zeroInput_mem (S := sh) (T := T) _ _)
    (zeroInput_norm _ _) (isLocalStochastic_depolWeight (S := sh) (T := T) hp0 hp1) hp0 hp⟩
  have h := hlow dec hXZ hXo (k := k) (by omega) (by omega) hp0 hp1
  rw [hXc] at h
  exact (frac_le_rounds_lower hk hp0 hp1 (T + 1)).trans h

/-- **The decoded error of every CSS `X`-memory with checks of weight at most three is
`Θ((T + 1) p^⌈D/2⌉)`.** Let the checks of the schedule `sh` be orthogonal with at most three slots,
let every qubit lie in at most `cX` `X`-check slots and `cZ` `Z`-check slots, and let `zL` be a
`Z`-logical commuting with the `X`-checks such that every `x` commuting with the `Z`-checks and with
odd overlap with `zL` has weight at least `D ≥ 1`, attained by `X`. Under location-wise depolarizing
noise of strength `p` below threshold, there is one reference syndrome `d₀` for which, on the
logical `|+⟩` input, no decoder is closer to the Born law than `(T + 1) a / (2 (1 + (T + 1) a))`
with `a = C(D, k) (p/16)^k (1 - p)^k` and `D < 2k ≤ 2D`, while minimum-weight decoding is within
`|faults| / (e Δ) · (2 e Δ)^D p^⌈D/2⌉ (1 + 2 e Δ) / (1 - 2 e Δ √p)`. -/
theorem ofSchedX_theta (sh : Sched V) (T : ℕ) (zL : V → F2)
    (horth : ∀ a b, sh.hX a ⬝ᵥ sh.hZ b = 0) (hzL : ∀ a, sh.hX a ⬝ᵥ zL = 0) {D : ℕ}
    (hD : ∀ x : V → F2, (∀ b, sh.hZ b ⬝ᵥ x = 0) → zL ⬝ᵥ x ≠ 0 → D ≤ hammingNorm x) {cX cZ : ℕ}
    (hX : ∀ q, (Finset.univ.filter fun p : Fin sh.nX × Fin sh.W =>
      sh.sX p.1 p.2 = some q).card ≤ cX)
    (hZ : ∀ q, (Finset.univ.filter fun p : Fin sh.nZ × Fin sh.W =>
      sh.sZ p.1 p.2 = some q).card ≤ cZ)
    (hW : sh.W ≤ 3) (hD1 : 1 ≤ D) {X : Finset V} (hXZ : ∀ b, sh.hZ b ⬝ᵥ F2.indicator X = 0)
    (hXo : zL ⬝ᵥ F2.indicator X ≠ 0) (hXc : X.card = D) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ 2)⁻¹) :
    ∃ d₀ : Fin (T + 2) × Fin sh.nZ → F2,
      (∀ dec : Decoder (dem (circHT (TSched.ofSched sh T))
          (detectorsHTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
          (faultModelHT (TSched.ofSched sh T))),
        ∀ {k : ℕ}, D < 2 * k → k ≤ D →
        ((T + 1 : ℕ) : ℝ) * ((D.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)) /
            (2 * (1 + ((T + 1 : ℕ) : ℝ) * ((D.choose k : ℝ) * ((p / 16) ^ k * (1 - p) ^ k)))) ≤
          tvDist (mixedDecodedOutLaw (circHT (TSched.ofSched sh T))
              (detectorsHTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
              (faultModelHT (TSched.ofSched sh T)) dec d₀
              (vecMulVec (plusInput sh T)
                (star (plusInput sh T)))
              (depolWeight sh T p))
            (liftIdeal (xBornLaw (fun _ : Unit => dataZ (S := sh) (T := T) zL)
              (plusInput sh T)))) ∧
      tvDist (mixedDecodedOutLaw (circHT (TSched.ofSched sh T))
          (detectorsHTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
          (faultModelHT (TSched.ofSched sh T))
          (dem (circHT (TSched.ofSched sh T))
            (detectorsHTM (TSched.ofSched sh T) ∅ fun _ : Unit => obsRow zL)
            (faultModelHT (TSched.ofSched sh T))).minWeightDecoder d₀
          (vecMulVec (plusInput sh T)
            (star (plusInput sh T)))
          (depolWeight sh T p))
        (liftIdeal (xBornLaw (fun _ : Unit => dataZ (S := sh) (T := T) zL)
          (plusInput sh T))) ≤
        (Fintype.card (Mech V sh.nX sh.nZ sh.W T) : ℝ) /
            (Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) *
          (2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) ^ D * p ^ ((D + 1) / 2) *
            (1 + 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ)) /
          (1 - 2 * Real.exp 1 * (memDelta sh.W cX cZ : ℝ) * Real.sqrt p) := by
  have hp1 : p ≤ 1 := hp.le.trans (threshold_le_one_memDelta _ _ _)
  have hN : (D - 1) * max 1 (sh.W / 2) < D := by rw [max_one_half_of_le_three hW]; omega
  obtain ⟨d₀, hup, hlow⟩ := ofSchedX_rounds sh T zL horth hzL hD hX hZ hD1 hN
    (DistProblem.isMinWeight_minWeightDecoder _)
  refine ⟨d₀, fun dec k hk hkD => ?_, hup (plusInput_mem (S := sh) (T := T) _ _)
    plusInput_norm (isLocalStochastic_depolWeight (S := sh) (T := T) hp0 hp1) hp0 hp⟩
  have h := hlow dec hXZ hXo (k := k) (by omega) (by omega) hp0 hp1
  rw [hXc] at h
  exact (frac_le_rounds_lower hk hp0 hp1 (T + 1)).trans h

end TVExtraction
