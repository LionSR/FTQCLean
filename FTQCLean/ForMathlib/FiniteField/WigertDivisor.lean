/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.DivisorBound
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Wigert's theorem on the maximal order of the divisor function

`limsup_{n → ∞} log d(n) · log log n / log n = log 2` (Wigert, 1907). We prove both halves:

* `Wigert.eventually_log_card_divisors_le`: for every `δ > 0`, eventually
  `log d(n) ≤ (1 + δ) log 2 · log n / log log n`;
* `Wigert.frequently_log_card_divisors_ge`: for arbitrarily large `n` (primorials),
  `log 2 · log n ≤ (log log n + log 2) log d(n)`.

## Proof

* **Upper bound.** Apply the explicit divisor bound
  `d(n) ≤ max(1, 1/(ε log 2))^{⌊2^{1/ε}⌋ + 1} n^ε` (`DivisorBound.card_divisors_le_rpow`) with
  `ε = (1 + δ/2) log 2 / log log n`. Then `2^{1/ε} = (log n)^θ` with `θ = 1/(1 + δ/2) < 1`, and
  the constant contributes `≪ (log n)^θ log log n = o(log n / log log n)`
  (`isLittleO_log_rpow_rpow_atTop`).
* **Lower bound.** For `n = y#`, `d(n) = 2^{π(y)}` (`card_divisors_prod_primes`) and
  `log n = θ(y) ≤ π(y) log y`. Chebyshev's `θ(y) ≥ y/2` for `y ≥ 10⁸` (`theta_ge_half`, from
  mathlib's `Chebyshev.theta_ge`) gives `log y ≤ log log n + log 2`.
-/

open Finset Real Filter

namespace Wigert

open DivisorBound

/-- **Wigert's upper bound**: for every `δ > 0`, eventually
`log d(n) ≤ (1 + δ) log 2 · log n / log log n`. -/
theorem eventually_log_card_divisors_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      log (#n.divisors : ℝ) ≤ (1 + δ) * log 2 * log n / log (log n) := by
  have hl2 : 0.6931471803 < log (2 : ℝ) := log_two_gt_d9
  set a := (1 + δ / 2) * log 2
  set θ := 1 / (1 + δ / 2)
  set c := δ / 2 * log 2
  have hθ1 : θ < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hθ0 : 0 ≤ θ := by positivity
  have hc : 0 < c := by positivity
  have hev : ∀ᶠ ℓ : ℝ in atTop, log ℓ ^ 2 ≤ c / 6 * ℓ ^ (1 - θ) ∧ exp 1 ≤ ℓ := by
    have hb := (isLittleO_log_rpow_rpow_atTop 2 (by linarith : 0 < 1 - θ)).bound
      (by positivity : 0 < c / 6)
    filter_upwards [hb, eventually_ge_atTop (exp 1)] with ℓ h1 h2
    refine ⟨?_, h2⟩
    have hℓ : 0 < ℓ := lt_of_lt_of_le (exp_pos 1) h2
    have hL : 1 ≤ log ℓ := by rwa [le_log_iff_exp_le hℓ]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    exact h1
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually hev, eventually_ge_atTop 1] with n ⟨h1, h2⟩ hn
  set ℓ := log (n : ℝ)
  set L := log ℓ
  have hℓ : 0 < ℓ := lt_of_lt_of_le (exp_pos 1) h2
  have hL : 1 ≤ L := by rw [le_log_iff_exp_le hℓ]; exact h2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set ε := a / L
  have hε : 0 < ε := by positivity
  set K := max 1 (1 / (ε * log 2))
  set T := ⌊(2 : ℝ) ^ (1 / ε)⌋₊ + 1
  have hK1 : 1 ≤ K := le_max_left _ _
  have hd0 : (0 : ℝ) < #n.divisors := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hbound := card_divisors_le_rpow n hε
  have hlogd : log (#n.divisors : ℝ) ≤ T * log K + ε * ℓ := by
    refine (log_le_log hd0 hbound).trans (le_of_eq ?_)
    rw [log_mul (by positivity) (by positivity), log_pow, log_rpow hn0]
  have h2θ : (2 : ℝ) ^ (1 / ε) = ℓ ^ θ := by
    rw [rpow_def_of_pos (by norm_num), rpow_def_of_pos hℓ]
    congr 1
    simp only [ε, a, θ]
    field_simp
    rfl
  have hT : (T : ℝ) ≤ ℓ ^ θ + 1 := by
    simp only [T]; push_cast
    rw [← h2θ]
    gcongr
    exact Nat.floor_le (by positivity)
  have hK : log K ≤ 3 * L := by
    have h3 : 1 / (ε * log 2) ≤ 3 * L := by
      rw [div_le_iff₀ (by positivity)]
      simp only [ε, a]
      rw [show 3 * L * ((1 + δ / 2) * log 2 / L * log 2) = 3 * (1 + δ / 2) * log 2 ^ 2 by
        field_simp]
      nlinarith
    have : K ≤ 1 + 3 * L := max_le (by linarith) (by linarith)
    have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < K)
    linarith
  have hKn : 0 ≤ log K := log_nonneg hK1
  have hℓθ : 1 ≤ ℓ ^ θ := Real.one_le_rpow (by linarith [exp_one_gt_d9]) hθ0
  have hsplit : ℓ ^ θ * ℓ ^ (1 - θ) = ℓ := by
    rw [← rpow_add hℓ, add_sub_cancel, rpow_one]
  have hmain : T * log K ≤ c * ℓ / L := by
    rw [le_div_iff₀ (by linarith)]
    calc (T : ℝ) * log K * L ≤ (ℓ ^ θ + 1) * (3 * L) * L := by gcongr
      _ ≤ 6 * ℓ ^ θ * L ^ 2 := by nlinarith
      _ ≤ 6 * ℓ ^ θ * (c / 6 * ℓ ^ (1 - θ)) := by gcongr
      _ = c * (ℓ ^ θ * ℓ ^ (1 - θ)) := by ring
      _ = c * ℓ := by rw [hsplit]
  calc log (#n.divisors : ℝ) ≤ T * log K + ε * ℓ := hlogd
    _ ≤ c * ℓ / L + a / L * ℓ := by linarith
    _ = (1 + δ) * log 2 * ℓ / L := by simp only [c, a]; field_simp; ring

lemma card_divisors_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    #(∏ p ∈ s, p).divisors = 2 ^ #s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    have hap : a.Prime := hs a (mem_insert_self a s)
    rw [prod_insert ha, Nat.Coprime.card_divisors_mul, ih hs', hap.divisors,
      card_pair hap.one_lt.ne, card_insert_of_notMem ha, pow_succ, mul_comm]
    refine Nat.Coprime.prod_right fun p hp => (Nat.coprime_primes hap (hs' p hp)).mpr ?_
    rintro rfl; exact ha hp

lemma theta_ge_half (y : ℕ) (hy : 10 ^ 8 ≤ y) : (y : ℝ) / 2 ≤ Chebyshev.theta y := by
  have h := Chebyshev.theta_ge y
  have hy' : (10 : ℝ) ^ 8 ≤ y := by exact_mod_cast hy
  have hy0 : (0 : ℝ) < y := by linarith
  have hl2 : 0.6931471803 < log (2 : ℝ) := log_two_gt_d9
  set t := (y : ℝ) ^ ((1 : ℝ) / 4)
  have ht : 100 ≤ t := by
    calc (100 : ℝ) = ((10 : ℝ) ^ 8) ^ ((1 : ℝ) / 4) := by
          rw [show ((10 : ℝ) ^ 8) = 100 ^ (4 : ℝ) by norm_num, ← rpow_mul (by norm_num)]
          norm_num
      _ ≤ t := rpow_le_rpow (by positivity) hy' (by norm_num)
  have ht4 : t ^ 4 = y := by
    rw [← rpow_natCast, ← rpow_mul hy0.le]; norm_num
  have hsq : √(y : ℝ) = t ^ 2 := by
    rw [← ht4, show t ^ 4 = (t ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]
  have hlogy : log (y : ℝ) ≤ 4 * t := by
    have := log_le_rpow_div hy0.le (by norm_num : (0 : ℝ) < 1 / 4)
    simp only [t]; linarith [show (y : ℝ) ^ ((1 : ℝ) / 4) / (1 / 4) = 4 * (y : ℝ) ^ ((1 : ℝ) / 4)
      by ring]
  have hlogy1 : log ((y : ℝ) + 1) ≤ 4 * t + 1 := by
    have h1 : log ((y : ℝ) + 1) ≤ log (2 * y) := log_le_log (by positivity) (by linarith)
    rw [log_mul (by norm_num) hy0.ne'] at h1
    have := Real.log_two_lt_d9
    linarith
  rw [hsq, ← ht4] at h
  rw [← ht4]
  have hlog0 : 0 ≤ log (y : ℝ) := log_nonneg (by linarith)
  rw [← ht4] at hlogy hlogy1 hlog0
  have e1 := mul_le_mul_of_nonneg_left hlogy (by positivity : (0 : ℝ) ≤ 2 * t ^ 2)
  have t3 : 100 * t ^ 3 ≤ t ^ 4 := by
    have : 0 ≤ t ^ 3 := by positivity
    nlinarith
  have t1 : 100 * t ≤ t ^ 3 := by nlinarith
  have t0 : 1 ≤ t := by linarith
  nlinarith

/-- **Wigert's bound is sharp**: for infinitely many `n` (primorials),
`log 2 · log n ≤ (log log n + log 2) · log d(n)`. -/
theorem frequently_log_card_divisors_ge (N : ℕ) :
    ∃ n ≥ N, log 2 * log n ≤ (log (log n) + log 2) * log (#n.divisors : ℝ) := by
  set y := max (10 ^ 8) (2 * N)
  have hy : 10 ^ 8 ≤ y := le_max_left _ _
  have hyN : 2 * N ≤ y := le_max_right _ _
  set n := primorial y
  have hθ : Chebyshev.theta y = log n := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  have hθge := theta_ge_half y hy
  have hy' : (10 : ℝ) ^ 8 ≤ y := by exact_mod_cast hy
  have hy0 : (0 : ℝ) < y := by linarith
  have hlogn : (y : ℝ) / 2 ≤ log n := hθ ▸ hθge
  have hd : #n.divisors = 2 ^ #(Nat.primesLE y) := by
    simp only [n, primorial]
    exact card_divisors_prod_primes _ fun p hp => (mem_filter.mp hp).2
  have hθle : log (n : ℝ) ≤ #(Nat.primesLE y) * log y := by
    rw [← hθ, Chebyshev.theta_eq_sum_primesLE_log]
    calc ∑ p ∈ Nat.primesLE y, log (p : ℝ) ≤ ∑ p ∈ Nat.primesLE y, log (y : ℝ) := by
          refine sum_le_sum fun p hp => ?_
          have hp' := hp
          rw [Nat.primesLE, Nat.mem_primesBelow] at hp'
          exact log_le_log (by exact_mod_cast hp'.2.pos) (by exact_mod_cast (by omega : p ≤ y))
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  refine ⟨n, ?_, ?_⟩
  · have : (N : ℝ) ≤ n := by
      have h1 : (N : ℝ) ≤ y / 2 := by
        have : ((2 * N : ℕ) : ℝ) ≤ y := by exact_mod_cast hyN
        push_cast at this; linarith
      have h2 : log (n : ℝ) ≤ n := (log_le_sub_one_of_pos (by
        exact_mod_cast (primorial_pos y))).trans (by linarith)
      linarith
    exact_mod_cast this
  · rw [hd]
    push_cast
    rw [log_pow]
    have hlogy : log (y : ℝ) ≤ log (log n) + log 2 := by
      rw [← log_mul (by linarith) (by norm_num)]
      exact log_le_log hy0 (by linarith)
    have hπ : (0 : ℝ) ≤ #(Nat.primesLE y) := by positivity
    have hl2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
    have hly : 0 ≤ log (y : ℝ) := log_nonneg (by linarith)
    calc log 2 * log (n : ℝ) ≤ log 2 * (#(Nat.primesLE y) * log y) := by gcongr
      _ ≤ log 2 * (#(Nat.primesLE y) * (log (log n) + log 2)) := by gcongr
      _ = (log (log n) + log 2) * (#(Nat.primesLE y) * log 2) := by ring

end Wigert
