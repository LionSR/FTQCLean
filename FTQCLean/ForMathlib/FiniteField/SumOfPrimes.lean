/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.SemiprimeAsymptotic

/-!
# The sum of the primes: `∑_{p ≤ N} p ~ N² / (2 log N)`

Counting the pairs `m < p ≤ N` gives `∑_{p ≤ N} p = N π(N) - ∑_{m < N} π(m)`. By the prime
number theorem `π(m) ≈ m / log m`, and `log m ≈ log N` for `m ≥ N^{1-δ}`, so
`∑_{m < N} π(m) ~ N² / (2 log N)` and hence `∑_{p ≤ N} p ~ N² / (2 log N)`.

## Main results

* `SumOfPrimes.sum_primes_eq`: `∑_{p ≤ N} p = N π(N) - ∑_{m < N} π(m)`.
* `SumOfPrimes.sum_pi_upper`, `SumOfPrimes.sum_pi_lower`: explicit two-sided bounds.
* `SumOfPrimes.tendsto_sum_primeCounting`: `∑_{m < N} π(m) log N / N² → 1/2`.
* `SumOfPrimes.tendsto_sum_primes`: `(∑_{p ≤ N} p) log N / N² → 1/2`.
-/

open Finset Real Filter Topology

namespace SumOfPrimes

/-- `∑_{p ≤ N} p = N π(N) - ∑_{m < N} π(m)`. -/
lemma sum_primes_eq (N : ℕ) :
    (∑ p ∈ Nat.primesLE N, (p : ℝ)) =
      N * Nat.primeCounting N - ∑ m ∈ range N, (Nat.primeCounting m : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, Mertens.sum_primesLE_succ (fun p => (p : ℝ)) N, ih]
    by_cases h : (N + 1).Prime
    · have e : Nat.primeCounting (N + 1) = Nat.primeCounting N + 1 := by
        rw [Nat.primeCounting, Nat.primeCounting, Nat.primeCounting', Nat.count_succ,
          ite_eq_left_of_eq_true _ _ (eq_true h)]
      rw [e, ite_eq_left_of_eq_true _ _ (eq_true h)]
      push_cast
      ring
    · have e : Nat.primeCounting (N + 1) = Nat.primeCounting N := by
        rw [Nat.primeCounting, Nat.primeCounting, Nat.primeCounting', Nat.count_succ,
          ite_eq_right_of_eq_false _ _ (eq_false h), add_zero]
      rw [e, ite_eq_right_of_eq_false _ _ (eq_false h)]
      push_cast
      ring

lemma sum_range_cast (N : ℕ) : ∑ m ∈ range N, (m : ℝ) = N * (N - 1) / 2 := by
  have h := Finset.sum_range_id_mul_two N
  have h' : (∑ m ∈ range N, (m : ℝ)) * 2 = N * (N - 1) := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; simp
    · have := congrArg (Nat.cast : ℕ → ℝ) h
      push_cast [Nat.cast_sub h0] at this
      linarith
  linarith

lemma primeCounting_le_self (m : ℕ) : (Nat.primeCounting m : ℝ) ≤ m := by
  have : Nat.primeCounting m ≤ m := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    calc #(Nat.primesLE m) ≤ #(Ioc 0 m) := card_le_card fun p hp => by
          rw [Nat.mem_primesLE] at hp; exact mem_Ioc.2 ⟨hp.2.pos, hp.1⟩
      _ = m := by simp
  exact_mod_cast this

/-- Upper bound: `∑_{m < N} π(m) log N / N² ≤ (1+η)/(2(1-δ)) + log N / N^δ + M₀ log N / N`. -/
lemma sum_pi_upper {η δ : ℝ} {M₀ : ℕ} (hM₀ : 3 ≤ M₀)
    (hM : ∀ M : ℕ, M₀ ≤ M → (Nat.primeCounting M : ℝ) ≤ (1 + η) * M / Real.log M)
    (hη : 0 ≤ η) (hδ0 : 0 < δ) (hδ1 : δ < 1) {N : ℕ} (hN : 2 ≤ N) :
    (∑ m ∈ range N, (Nat.primeCounting m : ℝ)) * Real.log N / (N : ℝ) ^ 2 ≤
      (1 + η) / (2 * (1 - δ)) + Real.log N / (N : ℝ) ^ δ + M₀ * Real.log N / N := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlN : 0 < Real.log N := Real.log_pos hN1
  have h1δ : 0 < 1 - δ := by linarith
  set c := (1 + η) / ((1 - δ) * Real.log N) with hc
  have hc0 : 0 ≤ c := by positivity
  set E := (N : ℝ) ^ (1 - δ) + M₀ with hE
  have hterm : ∀ m ∈ range N, (Nat.primeCounting m : ℝ) ≤ c * m + E := by
    intro m _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    by_cases h : M₀ ≤ m ∧ (N : ℝ) ^ (1 - δ) ≤ m
    · have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hM₀.trans h.1
      have hlm : 0 < Real.log m := Real.log_pos (by linarith)
      have hlog : (1 - δ) * Real.log N ≤ Real.log m := by
        have := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) h.2
        rwa [Real.log_rpow hN0] at this
      have h1 := hM m h.1
      have h2 : (1 + η) * m / Real.log m ≤ c * m := by
        rw [hc, div_mul_eq_mul_div, div_le_div_iff₀ hlm (by positivity)]
        have : 0 ≤ (1 + η) * m := by positivity
        nlinarith
      have : 0 ≤ E := by positivity
      linarith
    · have hle := primeCounting_le_self m
      have hmE : (m : ℝ) ≤ E := by
        rcases not_and_or.1 h with h' | h'
        · push Not at h'
          have : (m : ℝ) ≤ M₀ := by exact_mod_cast h'.le
          have : 0 ≤ (N : ℝ) ^ (1 - δ) := Real.rpow_nonneg hN0.le _
          linarith
        · push Not at h'
          have : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg _
          linarith
      have : 0 ≤ c * m := by positivity
      linarith
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, sum_range_cast] at hsum
  have hsum' : ∑ m ∈ range N, (Nat.primeCounting m : ℝ) ≤ c * ((N : ℝ) ^ 2 / 2) + N * E := by
    have : c * (N * (N - 1) / 2) ≤ c * ((N : ℝ) ^ 2 / 2) := by
      apply mul_le_mul_of_nonneg_left _ hc0
      nlinarith
    linarith
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hN2]
  have h1 := mul_le_mul_of_nonneg_right hsum' hlN.le
  have e1 : (c * ((N : ℝ) ^ 2 / 2) + N * E) * Real.log N =
      (1 + η) / (2 * (1 - δ)) * (N : ℝ) ^ 2 +
        (N : ℝ) ^ (1 - δ) * N * Real.log N + M₀ * N * Real.log N := by
    rw [hc, hE]; field_simp; ring
  have e2 : ((1 + η) / (2 * (1 - δ)) + Real.log N / (N : ℝ) ^ δ + M₀ * Real.log N / N) *
      (N : ℝ) ^ 2 = (1 + η) / (2 * (1 - δ)) * (N : ℝ) ^ 2 +
        Real.log N * ((N : ℝ) ^ 2 / (N : ℝ) ^ δ) + M₀ * N * Real.log N := by
    field_simp
  have e3 : (N : ℝ) ^ 2 / (N : ℝ) ^ δ = (N : ℝ) ^ (1 - δ) * N := by
    rw [Real.rpow_sub hN0, Real.rpow_one]
    have : (N : ℝ) ^ δ ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
    field_simp
  rw [e2, e3]
  rw [e1] at h1
  linarith

/-- Lower bound: `(1-η)(1 - 1/N)/2 - M₀ log N / N ≤ ∑_{m < N} π(m) log N / N²`. -/
lemma sum_pi_lower {η : ℝ} {M₀ : ℕ} (hM₀ : 3 ≤ M₀)
    (hM : ∀ M : ℕ, M₀ ≤ M → (1 - η) * M / Real.log M ≤ (Nat.primeCounting M : ℝ))
    (hη0 : 0 ≤ η) (hη : η ≤ 1) {N : ℕ} (hN : 2 ≤ N) (hlN1 : 1 ≤ Real.log N) :
    (1 - η) * (1 - 1 / N) / 2 - M₀ * Real.log N / N ≤
      (∑ m ∈ range N, (Nat.primeCounting m : ℝ)) * Real.log N / (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hlN : 0 < Real.log N := by linarith
  have h1η : 0 ≤ 1 - η := by linarith
  have hterm : ∀ m ∈ range N, (1 - η) / Real.log N * m - M₀ ≤ (Nat.primeCounting m : ℝ) := by
    intro m hm
    have hmN : m < N := mem_range.1 hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    by_cases h : M₀ ≤ m
    · have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hM₀.trans h
      have hlm : 0 < Real.log m := Real.log_pos (by linarith)
      have hlmN : Real.log m ≤ Real.log N :=
        Real.log_le_log (by linarith) (by exact_mod_cast hmN.le)
      have h1 := hM m h
      have h2 : (1 - η) / Real.log N * m ≤ (1 - η) * m / Real.log m := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) hlm hlmN
      have : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg _
      linarith
    · push Not at h
      have hmM : (m : ℝ) ≤ M₀ := by exact_mod_cast h.le
      have h2 : (1 - η) / Real.log N * m ≤ m := by
        have : (1 - η) / Real.log N ≤ 1 := by rw [div_le_one hlN]; linarith
        nlinarith
      have : (0 : ℝ) ≤ Nat.primeCounting m := Nat.cast_nonneg _
      linarith
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, sum_range_cast] at hsum
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hN2]
  have h1 := mul_le_mul_of_nonneg_right hsum hlN.le
  have e1 : ((1 - η) / Real.log N * (N * (N - 1) / 2) - N * M₀) * Real.log N =
      (1 - η) * (N * (N - 1) / 2) - N * M₀ * Real.log N := by
    field_simp
  have e2 : ((1 - η) * (1 - 1 / N) / 2 - M₀ * Real.log N / N) * (N : ℝ) ^ 2 =
      (1 - η) * (N * (N - 1) / 2) - N * M₀ * Real.log N := by
    field_simp
  rw [e2]
  rw [e1] at h1
  linarith

/-- `∑_{m < N} π(m) ~ N² / (2 log N)`. -/
theorem tendsto_sum_primeCounting :
    Tendsto (fun N : ℕ => (∑ m ∈ range N, (Nat.primeCounting m : ℝ)) * Real.log N / (N : ℝ) ^ 2)
      atTop (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min ε 1 := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact lt_min hε one_pos
  have he1 : e ≤ 1 := by rw [he]; exact min_le_right _ _
  have heε : e ≤ ε := by rw [he]; exact min_le_left _ _
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = e / 8 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  obtain ⟨M₀, hM₀3, hMb⟩ := Semiprimes.pnt_bounds hη0
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hE3 : ∀ᶠ N : ℕ in atTop, Real.log N / (N : ℝ) ^ η < e / 8 :=
    ((ElementaryPNT.tendsto_log_div_rpow hη0).comp hn).eventually (gt_mem_nhds (by positivity))
  have hE4 : ∀ᶠ N : ℕ in atTop, M₀ * (Real.log N / (N : ℝ) ^ (1 : ℝ)) < e / 8 := by
    have := ((ElementaryPNT.tendsto_log_div_rpow one_pos).comp hn).const_mul (M₀ : ℝ)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  have hE5 : ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ < e / 8 :=
    (tendsto_inv_atTop_zero.comp hn).eventually (gt_mem_nhds (by positivity))
  have hE2 : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log N :=
    (tendsto_log_atTop.comp hn).eventually_ge_atTop 1
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (hE2.and (hE3.and (hE4.and (hE5.and (eventually_ge_atTop 2)))))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h2, h3, h4, h5, h6⟩ := hN₀ N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [Real.rpow_one] at h4
  have h4' : M₀ * Real.log N / N < e / 8 := by rw [mul_div_assoc]; exact h4
  have hU := sum_pi_upper hM₀3 (fun M hM => (hMb M hM).2) hη0.le hη0 (by rw [hη]; linarith) h6
  have hL := sum_pi_lower hM₀3 (fun M hM => (hMb M hM).1) hη0.le (by rw [hη]; linarith) h6 h2
  have hratio : (1 + η) / (2 * (1 - η)) ≤ 1 / 2 + e / 4 := by
    rw [div_le_iff₀ (by rw [hη]; linarith), hη]
    nlinarith [mul_nonneg he0.le (by linarith : (0 : ℝ) ≤ 4 - e)]
  have hlow : (1 - η) * (1 - 1 / N) / 2 ≥ 1 / 2 - e / 8 := by
    have e1 : (1 - η) * (1 - 1 / N) / 2 = 1 / 2 - η / 2 - (1 - η) * (N : ℝ)⁻¹ / 2 := by
      field_simp
    rw [e1, hη]
    have : (1 - e / 8) * (N : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ := by
      have : 0 ≤ (N : ℝ)⁻¹ := by positivity
      nlinarith
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **The sum of the primes**: `∑_{p ≤ N} p ~ N² / (2 log N)`. -/
theorem tendsto_sum_primes :
    Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesLE N, (p : ℝ)) * Real.log N / (N : ℝ) ^ 2) atTop
      (𝓝 (1 / 2)) := by
  have h := ElementaryPNT.tendsto_primeCounting_mul_log_div.sub tendsto_sum_primeCounting
  have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [sum_primes_eq]
  field_simp

end SumOfPrimes
