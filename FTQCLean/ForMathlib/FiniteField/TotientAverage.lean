/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.ElementaryEstimates
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# The average order of Euler's totient function

We prove Mertens' estimate `∑_{m ≤ N} φ(m) = 3N²/π² + O(N log N)` with an explicit constant:
`|∑_{m ≤ N} φ(m) - 3N²/π²| ≤ N (1 + log N)` for `N ≥ 1`.

Ingredients:

* `∑_{d ≥ 1} μ(d)/d² = 6/π²` (`hasSum_moebius_div_sq`), from `L(ζ, 2) · L(μ, 2) = 1` and
  `ζ(2) = π²/6` in mathlib, with the tail bound `|6/π² - ∑_{d ≤ N} μ(d)/d²| ≤ 1/N`;
* `φ = μ ∗ id` (`totient_eq_sum`) and double counting `d k ≤ N` (`sum_divisors_double`), giving
  `∑_{m ≤ N} φ(m) = ∑_{d ≤ N} μ(d) ⌊N/d⌋(⌊N/d⌋ + 1)/2`;
* `|q(q+1)/2 - x²/2| ≤ x/2` for `q = ⌊x⌋`, and `∑_{d ≤ N} 1/d ≤ 1 + log N`.

Equivalently, the proportion of coprime pairs `(a, b)` with `1 ≤ b ≤ a ≤ N` tends to `6/π²`.
-/

open Finset Real Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace TotientAverage

/-- `∑_{d ≥ 1} μ(d)/d² = 6/π²`. -/
theorem hasSum_moebius_div_sq :
    HasSum (fun n : ℕ => (μ n : ℝ) / (n : ℝ) ^ 2) (6 / Real.pi ^ 2) := by
  have hs : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hsum := (LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  have hL : LSeries (fun n => (μ n : ℂ)) 2 = 6 / (Real.pi : ℂ) ^ 2 := by
    have h := LSeries_zeta_mul_Lseries_moebius hs
    rw [LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at h
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    linear_combination 6 * h
  rw [hL] at hsum
  have e : LSeries.term (fun n => (μ n : ℂ)) 2 =
      fun n : ℕ => (((μ n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn]
      push_cast
      congr 1
      norm_num
  rw [LSeriesHasSum, e] at hsum
  have : ((6 / Real.pi ^ 2 : ℝ) : ℂ) = 6 / (Real.pi : ℂ) ^ 2 := by push_cast; rfl
  rw [← this] at hsum
  exact Complex.hasSum_ofReal.mp hsum


/-- `f n = μ(n)/n²`. -/
noncomputable def f (n : ℕ) : ℝ := (μ n : ℝ) / (n : ℝ) ^ 2

lemma abs_f_le (n : ℕ) : |f n| ≤ 1 / (n : ℝ) ^ 2 := by
  rw [f, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
  exact div_le_div_of_nonneg_right (ElementaryEstimates.abs_moebius_le n) (sq_nonneg _)

lemma sum_inv_sq_Ico_le (N K : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Ico (N + 1) (N + 1 + K), 1 / (d : ℝ) ^ 2 ≤ 1 / N - 1 / ((N + K : ℕ) : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [← add_assoc, sum_Ico_succ_top (by omega)]
    have hm : (1 : ℝ) ≤ ((N + K : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + K)
    set m : ℝ := ((N + K : ℕ) : ℝ)
    have e1 : (((N + 1 + K : ℕ)) : ℝ) = m + 1 := by simp only [m]; push_cast; ring
    have e2 : (((N + (K + 1) : ℕ)) : ℝ) = m + 1 := by simp only [m]; push_cast; ring
    rw [e1, e2]
    have h1 : 1 / (m + 1) ^ 2 ≤ 1 / (m * (m + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h2 : 1 / m - 1 / (m + 1) = 1 / (m * (m + 1)) := by
      have : m ≠ 0 := by linarith
      field_simp
      ring
    linarith

/-- The tail bound `|6/π² - ∑_{d ≤ N} μ(d)/d²| ≤ 1/N`. -/
theorem abs_sub_partial_le (N : ℕ) (hN : 1 ≤ N) :
    |∑ d ∈ range (N + 1), f d - 6 / Real.pi ^ 2| ≤ (1 : ℝ) / N := by
  have ht := hasSum_moebius_div_sq.tendsto_sum_nat
  have ht2 := (ht.sub_const (∑ d ∈ range (N + 1), f d)).abs
  have hlim : Filter.Tendsto (fun K => |∑ d ∈ range K, f d - ∑ d ∈ range (N + 1), f d|)
      Filter.atTop (nhds |6 / Real.pi ^ 2 - ∑ d ∈ range (N + 1), f d|) := ht2
  rw [abs_sub_comm]
  refine le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨N + 1, fun K hK => ?_⟩)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hK
  rw [← sum_range_add_sum_Ico _ hK, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun d _ => abs_f_le d).trans ?_
  refine (sum_inv_sq_Ico_le N j hN).trans ?_
  have : 0 ≤ 1 / ((N + j : ℕ) : ℝ) := by positivity
  linarith

/-- Double counting `d k = m ≤ N`. -/
lemma sum_divisors_double (F : ℕ → ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Ioc 0 N, ∑ d ∈ m.divisors, F d (m / d) =
      ∑ d ∈ Ioc 0 N, ∑ k ∈ Ioc 0 (N / d), F d k := by
  rw [sum_congr rfl fun m hm => by rw [← ElementaryEstimates.divisors_eq_filter hm, sum_filter]]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_Ioc] at hd
  rw [← sum_filter]
  refine sum_nbij' (· / d) (d * ·) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_filter, mem_Ioc] at hm ⊢
    exact ⟨Nat.div_pos (Nat.le_of_dvd hm.1.1 hm.2) hd.1, Nat.div_le_div_right hm.1.2⟩
  · intro k hk
    simp only [mem_filter, mem_Ioc] at hk ⊢
    refine ⟨⟨Nat.mul_pos hd.1 hk.1, ?_⟩, Nat.dvd_mul_right d k⟩
    calc d * k ≤ d * (N / d) := Nat.mul_le_mul_left d hk.2
      _ ≤ N := Nat.mul_div_le N d
  · intro m hm
    simp only [mem_filter] at hm
    exact Nat.mul_div_cancel' hm.2
  · intro k _
    exact Nat.mul_div_cancel_left k hd.1
  · intro m _
    rfl

/-- `φ(m) = ∑_{d ∣ m} μ(d) (m/d)`. -/
lemma totient_eq_sum (m : ℕ) (hm : 0 < m) :
    (φ m : ℝ) = ∑ d ∈ m.divisors, (μ d : ℝ) * ((m / d : ℕ) : ℝ) := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := fun n => (φ n : ℤ))
    (g := fun n => (n : ℤ))).mp (fun n _ => by exact_mod_cast Nat.sum_totient n) m hm
  simp only [Int.cast_id] at h
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (μ a : ℤ) * (b : ℤ))] at h
  have h2 := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at h2
  exact h2.symm

lemma sum_Ioc_id (q : ℕ) : ∑ k ∈ Ioc 0 q, (k : ℝ) = q * (q + 1) / 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le q), ih]
    push_cast
    ring

lemma gauss_err {q x : ℝ} (h0 : 0 ≤ q) (h1 : x - 1 < q) (h2 : q ≤ x) (_hx : 1 ≤ x) :
    |q * (q + 1) / 2 - x ^ 2 / 2| ≤ x / 2 := by
  rw [abs_le]
  constructor <;> nlinarith

/-- **Average order of Euler's totient**: for `N ≥ 1`,
`|∑_{m ≤ N} φ(m) - 3N²/π²| ≤ N (1 + log N)`. -/
theorem abs_sum_totient_sub_le (N : ℕ) (hN : 1 ≤ N) :
    |∑ m ∈ Ioc 0 N, (φ m : ℝ) - 3 * N ^ 2 / Real.pi ^ 2| ≤ N * (1 + Real.log N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  -- step 1: rewrite via the double counting
  have h1 : ∑ m ∈ Ioc 0 N, (φ m : ℝ) =
      ∑ d ∈ Ioc 0 N, (μ d : ℝ) * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) := by
    rw [sum_congr rfl fun m hm => totient_eq_sum m (mem_Ioc.mp hm).1,
      sum_divisors_double (fun d k => (μ d : ℝ) * (k : ℝ)) N]
    refine sum_congr rfl fun d _ => ?_
    rw [← mul_sum, sum_Ioc_id]
  -- step 2: compare with the main term
  set S := ∑ d ∈ range (N + 1), f d
  have hS : S = ∑ d ∈ Ioc 0 N, f d := by
    simp only [S]
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    have e : Ico (0 + 1) (N + 1) = Ioc 0 N := by ext k; simp only [mem_Ico, mem_Ioc]; omega
    rw [e]
    simp [f]
  have hmain : ∑ d ∈ Ioc 0 N, (μ d : ℝ) * ((N : ℝ) / d) ^ 2 / 2 = (N : ℝ) ^ 2 / 2 * S := by
    rw [hS, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have : (d : ℝ) ≠ 0 := by
      have := (mem_Ioc.mp hd).1; positivity
    simp only [f]
    field_simp
  have herr : |∑ m ∈ Ioc 0 N, (φ m : ℝ) - (N : ℝ) ^ 2 / 2 * S| ≤
      N / 2 * (1 + Real.log N) := by
    rw [h1, ← hmain, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Ioc 0 N, |(μ d : ℝ) * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) -
          (μ d : ℝ) * ((N : ℝ) / d) ^ 2 / 2|
        ≤ ∑ d ∈ Ioc 0 N, (N : ℝ) / 2 * (1 / d) := by
          refine sum_le_sum fun d hd => ?_
          rw [mem_Ioc] at hd
          have hd0 : (0 : ℝ) < d := by exact_mod_cast hd.1
          have hx : (1 : ℝ) ≤ (N : ℝ) / d := by
            rw [le_div_iff₀ hd0, one_mul]; exact_mod_cast hd.2
          have hq1 : ((N / d : ℕ) : ℝ) ≤ N / d := Nat.cast_div_le
          have hq2 : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
            have hb : (N : ℝ) < ((N / d : ℕ) : ℝ) * d + d := by
              exact_mod_cast Nat.lt_div_mul_add hd.1
            rw [div_sub_one hd0.ne', div_lt_iff₀ hd0]; linarith
          have hg := gauss_err (Nat.cast_nonneg _) hq2 hq1 hx
          have e : (μ d : ℝ) * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) -
              (μ d : ℝ) * ((N : ℝ) / d) ^ 2 / 2 = (μ d : ℝ) *
                (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 - ((N : ℝ) / d) ^ 2 / 2) := by
            ring
          rw [e, abs_mul]
          calc |(μ d : ℝ)| *
                |((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2 - ((N : ℝ) / d) ^ 2 / 2|
              ≤ 1 * ((N : ℝ) / d / 2) :=
                mul_le_mul (ElementaryEstimates.abs_moebius_le d) hg (abs_nonneg _) zero_le_one
            _ = (N : ℝ) / 2 * (1 / d) := by ring
      _ = (N : ℝ) / 2 * ∑ d ∈ Ioc 0 N, 1 / (d : ℝ) := by rw [mul_sum]
      _ ≤ (N : ℝ) / 2 * (1 + Real.log N) := by
          gcongr
          have := harmonic_le_one_add_log N
          rwa [ElementaryEstimates.harmonic_eq] at this
  have htail := abs_sub_partial_le N hN
  have hconst : |(N : ℝ) ^ 2 / 2 * S - 3 * N ^ 2 / Real.pi ^ 2| ≤ (N : ℝ) / 2 := by
    have e : (N : ℝ) ^ 2 / 2 * S - 3 * N ^ 2 / Real.pi ^ 2 =
        (N : ℝ) ^ 2 / 2 * (S - 6 / Real.pi ^ 2) := by
      ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    calc (N : ℝ) ^ 2 / 2 * |S - 6 / Real.pi ^ 2| ≤ (N : ℝ) ^ 2 / 2 * (1 / N) := by gcongr
      _ = (N : ℝ) / 2 := by field_simp
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  calc |∑ m ∈ Ioc 0 N, (φ m : ℝ) - 3 * N ^ 2 / Real.pi ^ 2|
      ≤ |∑ m ∈ Ioc 0 N, (φ m : ℝ) - (N : ℝ) ^ 2 / 2 * S| +
          |(N : ℝ) ^ 2 / 2 * S - 3 * N ^ 2 / Real.pi ^ 2| := abs_sub_le _ _ _
    _ ≤ N / 2 * (1 + Real.log N) + N / 2 := add_le_add herr hconst
    _ ≤ N * (1 + Real.log N) := by nlinarith

end TotientAverage
