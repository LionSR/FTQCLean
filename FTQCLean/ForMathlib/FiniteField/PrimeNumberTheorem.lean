/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.ElementaryPNT2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The prime number theorem

From `ψ(x)/x → 1` (`ElementaryPNT.tendsto_psi_div`, the Erdős–Selberg elementary proof) we
derive the other standard forms.

* `ElementaryPNT.tendsto_theta_div`: `θ(x)/x → 1`, since `|ψ(x) - θ(x)| ≤ 2 √x log x`.
* `ElementaryPNT.tendsto_primeCounting_mul_log_div`: **`π(N) ~ N / log N`**. The lower bound is
  `θ(N) ≤ π(N) log N`. For the upper bound, the primes in `(N^{1-η}, N]` each contribute at
  least `(1 - η) log N` to `θ(N)`, and there are at most `N^{1-η}` smaller primes.
-/

open Finset Real Filter Topology
open scoped Chebyshev

namespace ElementaryPNT

/-- `log x / x^r → 0` for `r > 0`. -/
lemma tendsto_log_div_rpow {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ => Real.log x / x ^ r) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero

/-- **The prime number theorem** for `θ`: `θ(x)/x → 1`. -/
theorem tendsto_theta_div : Tendsto (fun x => θ x / x) atTop (𝓝 1) := by
  have h1 := tendsto_psi_div
  have h2 : Tendsto (fun x : ℝ => 2 * (Real.log x / x ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_log_div_rpow (r := 1 / 2) (by norm_num)).const_mul 2
  have h3 : Tendsto (fun x => ψ x / x - θ x / x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have h := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
    have hs : x ^ (1 / 2 : ℝ) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
    rw [hs]
    have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
    have hsx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    calc |ψ x - θ x| ≤ 2 * Real.sqrt x * Real.log x := h
      _ = 2 * (Real.log x / Real.sqrt x) * x := by
          field_simp
          rw [Real.sq_sqrt hx0.le]
          ring
  have := h1.sub h3
  simpa using this

lemma theta_le_primeCounting_mul_log (N : ℕ) : θ N ≤ (Nat.primeCounting N : ℝ) * Real.log N := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, ← Nat.primesLE_card_eq_primeCounting]
  calc ∑ p ∈ Nat.primesLE N, Real.log p ≤ ∑ _p ∈ Nat.primesLE N, Real.log N := by
        refine sum_le_sum fun p hp => ?_
        have hp := Nat.mem_primesLE.1 hp
        exact Real.log_le_log (by exact_mod_cast hp.2.pos) (by exact_mod_cast hp.1)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Primes above `N^{1-η}` dominate: `π(N) log N ≤ θ(N)/(1-η) + N^{1-η} log N`. -/
lemma primeCounting_mul_log_le {N : ℕ} (hN : 1 ≤ N) {η : ℝ} (hη1 : η < 1) :
    (Nat.primeCounting N : ℝ) * Real.log N ≤
      θ N / (1 - η) + (N : ℝ) ^ (1 - η) * Real.log N := by
  set M := (N : ℝ) ^ (1 - η) with hM
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hM0 : 0 < M := Real.rpow_pos_of_pos hN0 _
  have hlN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hlM : Real.log M = (1 - η) * Real.log N := Real.log_rpow hN0 _
  set s := Nat.primesLE N
  have hsplit := card_filter_add_card_filter_not (s := s) (fun p : ℕ => (p : ℝ) ≤ M)
  have hc1 : (#(s.filter fun p : ℕ => (p : ℝ) ≤ M) : ℝ) ≤ M := by
    have : s.filter (fun p : ℕ => (p : ℝ) ≤ M) ⊆ Icc 1 ⌊M⌋₊ := by
      intro p hp
      rw [mem_filter] at hp
      have hpp := (Nat.mem_primesLE.1 hp.1).2
      exact mem_Icc.2 ⟨hpp.one_lt.le, Nat.le_floor hp.2⟩
    have h := card_le_card this
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact (Nat.cast_le.2 h).trans (Nat.floor_le hM0.le)
  have hθ : (#(s.filter fun p : ℕ => ¬(p : ℝ) ≤ M) : ℝ) * ((1 - η) * Real.log N) ≤ θ N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, ← hlM]
    calc (#(s.filter fun p : ℕ => ¬(p : ℝ) ≤ M) : ℝ) * Real.log M
        = ∑ _p ∈ s.filter (fun p : ℕ => ¬(p : ℝ) ≤ M), Real.log M := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ s.filter (fun p : ℕ => ¬(p : ℝ) ≤ M), Real.log p := by
          refine sum_le_sum fun p hp => ?_
          rw [mem_filter] at hp
          push Not at hp
          exact Real.log_le_log hM0 hp.2.le
      _ ≤ ∑ p ∈ s, Real.log p := by
          refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ => ?_
          exact Real.log_natCast_nonneg p
  have hπ : (Nat.primeCounting N : ℝ) = #(s.filter fun p : ℕ => (p : ℝ) ≤ M) +
      #(s.filter fun p : ℕ => ¬(p : ℝ) ≤ M) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast hsplit.symm
  have h1η : 0 < 1 - η := by linarith
  rw [hπ]
  have : (#(s.filter fun p : ℕ => ¬(p : ℝ) ≤ M) : ℝ) * Real.log N ≤ θ N / (1 - η) := by
    rw [le_div_iff₀ h1η]
    linarith
  have := mul_le_mul_of_nonneg_right hc1 hlN
  nlinarith

/-- **The prime number theorem**: `π(N) log N / N → 1`, i.e. `π(N) ~ N / log N`. -/
theorem tendsto_primeCounting_mul_log_div :
    Tendsto (fun N : ℕ => (Nat.primeCounting N : ℝ) * Real.log N / N) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := min (1 / 2) (ε / 8) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hη8 : η ≤ ε / 8 := min_le_right _ _
  have hθ := (tendsto_theta_div.comp tendsto_natCast_atTop_atTop)
  have hl := ((tendsto_log_div_rpow hη0).comp tendsto_natCast_atTop_atTop)
  rw [Metric.tendsto_atTop] at hθ hl
  obtain ⟨N₁, hN₁⟩ := hθ η hη0
  obtain ⟨N₂, hN₂⟩ := hl η hη0
  refine ⟨max 1 (max N₁ N₂), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have h1 := hN₁ N ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have h2 := hN₂ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  simp only [Function.comp, Real.dist_eq] at h1 h2
  rw [sub_zero] at h2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hNη : 0 < (N : ℝ) ^ η := Real.rpow_pos_of_pos hN0 _
  rw [abs_lt] at h1
  rw [abs_of_nonneg (by positivity)] at h2
  have hlow := theta_le_primeCounting_mul_log N
  have hup := primeCounting_mul_log_le hN1 (η := η) (by linarith)
  -- `N^{1-η} log N / N = log N / N^η`
  have hpow : (N : ℝ) ^ (1 - η) * Real.log N / N = Real.log N / (N : ℝ) ^ η := by
    rw [Real.rpow_sub hN0, Real.rpow_one]
    field_simp
  have hlo : 1 - η < (Nat.primeCounting N : ℝ) * Real.log N / N := by
    have : θ N / N ≤ (Nat.primeCounting N : ℝ) * Real.log N / N :=
      div_le_div_of_nonneg_right hlow hN0.le
    linarith [h1.1]
  have hhi : (Nat.primeCounting N : ℝ) * Real.log N / N ≤
      θ N / N / (1 - η) + Real.log N / (N : ℝ) ^ η := by
    rw [← hpow, show θ (N : ℝ) / N / (1 - η) = θ N / (1 - η) / N by ring, ← add_div]
    exact div_le_div_of_nonneg_right hup hN0.le
  have h1η : 0 < 1 - η := by linarith
  have hfrac : θ N / N / (1 - η) ≤ 1 + 4 * η := by
    rw [div_le_iff₀ h1η]
    nlinarith [h1.2]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end ElementaryPNT
