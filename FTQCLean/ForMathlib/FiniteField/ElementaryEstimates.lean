/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.MertensSecond
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Elementary estimates of multiplicative number theory

* `sum_moebius_mul_div`: `∑_{n ≤ N} μ(n) ⌊N/n⌋ = 1`.
* `abs_sum_moebius_div_le`: `|∑_{n ≤ N} μ(n)/n| ≤ 1`.
* `sum_card_divisors`: `∑_{m ≤ N} d(m) = ∑_{k ≤ N} ⌊N/k⌋`.
* `abs_sum_card_divisors_sub_le`: Dirichlet's estimate `|∑_{m ≤ N} d(m) - N log N| ≤ N`.
* `abs_sum_neg_log_sub_log_log_le`: Mertens' third theorem,
  `|∑_{p ≤ N} -log(1 - 1/p) - log log N| ≤ 12`.
* `exp_bounds_log_mul_prod`: `e^{-12} ≤ log N · ∏_{p ≤ N} (1 - 1/p) ≤ e^{12}`.

All proofs are by double counting `d ∣ m ≤ N` (`sum_mul_div`), the bounds
`x - 1 < ⌊x⌋ ≤ x`, harmonic-number bounds from mathlib, and Mertens' second theorem.
-/

open Finset Real Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElementaryEstimates

lemma sum_divisors_moebius (m : ℕ) : ∑ d ∈ m.divisors, (μ d : ℤ) = if m = 1 then 1 else 0 := by
  have := congrArg (fun f : ArithmeticFunction ℤ => f m) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at this
  exact this

lemma divisors_eq_filter {N m : ℕ} (hm : m ∈ Ioc 0 N) :
    {d ∈ Ioc 0 N | d ∣ m} = m.divisors := by
  rw [mem_Ioc] at hm
  ext d
  simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
  constructor
  · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
  · rintro ⟨h, -⟩
    have := Nat.le_of_dvd hm.1 h
    exact ⟨⟨Nat.pos_of_dvd_of_pos h hm.1, by omega⟩, h⟩

/-- Double counting over `d ∣ m ≤ N`. -/
lemma sum_mul_div {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, (N / d) • f d = ∑ m ∈ Ioc 0 N, ∑ d ∈ m.divisors, f d := by
  have h : ∀ d, (N / d) • f d = ∑ m ∈ Ioc 0 N, if d ∣ m then f d else 0 := by
    intro d
    rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [← sum_filter, divisors_eq_filter hm]

/-- `∑_{n ≤ N} μ(n) ⌊N/n⌋ = 1` for `N ≥ 1`. -/
theorem sum_moebius_mul_div (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Ioc 0 N, (μ n : ℤ) * (N / n : ℕ) = 1 := by
  have := sum_mul_div (fun d => (μ d : ℤ)) N
  simp only [nsmul_eq_mul] at this
  rw [sum_congr rfl fun n _ => mul_comm _ _, this]
  simp_rw [sum_divisors_moebius]
  rw [sum_ite_eq' (Ioc 0 N) 1 (fun _ => (1 : ℤ))]
  simp only [mem_Ioc, zero_lt_one, true_and, hN, ↓reduceIte]

lemma abs_moebius_le (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  rcases moebius_eq_or n with h | h | h <;> simp [h]

/-- `|∑_{n ≤ N} μ(n)/n| ≤ 1`. -/
theorem abs_sum_moebius_div_le (N : ℕ) : |∑ n ∈ Ioc 0 N, (μ n : ℝ) / n| ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∑ n ∈ Ioc 0 N, (μ n : ℝ) * ((N / n : ℕ) : ℝ) = 1 := by
    have h := congrArg (Int.cast : ℤ → ℝ) (sum_moebius_mul_div N hN)
    push_cast at h
    exact h
  set fr : ℕ → ℝ := fun n => (N : ℝ) / n - ((N / n : ℕ) : ℝ)
  have hfr : ∀ n ∈ Ioc 0 N, |fr n| ≤ if n = 1 then 0 else 1 := by
    intro n hn
    rw [mem_Ioc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    split_ifs with h1
    · subst h1; simp [fr]
    · have ha : ((N / n : ℕ) : ℝ) ≤ N / n := Nat.cast_div_le
      have hb : (N : ℝ) < ((N / n : ℕ) : ℝ) * n + n := by exact_mod_cast Nat.lt_div_mul_add hn.1
      have hc : (N : ℝ) / n < ((N / n : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hn0]; linarith
      rw [abs_le]; constructor <;> simp only [fr] <;> linarith
  have hsum : (N : ℝ) * ∑ n ∈ Ioc 0 N, (μ n : ℝ) / n =
      1 + ∑ n ∈ Ioc 0 N, (μ n : ℝ) * fr n := by
    rw [← h1, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [fr]; ring
  have hbound : |∑ n ∈ Ioc 0 N, (μ n : ℝ) * fr n| ≤ N - 1 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Ioc 0 N, |(μ n : ℝ) * fr n| ≤ ∑ n ∈ Ioc 0 N, (if n = 1 then (0 : ℝ) else 1) := by
          refine sum_le_sum fun n hn => ?_
          rw [abs_mul]
          have := hfr n hn
          have h0 : 0 ≤ |fr n| := abs_nonneg _
          calc |(μ n : ℝ)| * |fr n| ≤ 1 * |fr n| :=
                mul_le_mul_of_nonneg_right (abs_moebius_le n) h0
            _ ≤ _ := by rw [one_mul]; exact this
      _ = N - 1 := by
          rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
          have e : {n ∈ Ioc 0 N | ¬n = 1} = Ioc 1 N := by
            ext n; simp only [mem_filter, mem_Ioc]; omega
          rw [e, Nat.card_Ioc, Nat.cast_sub hN]
          simp
  have h2 : |(N : ℝ) * ∑ n ∈ Ioc 0 N, (μ n : ℝ) / n| ≤ N := by
    rw [hsum]
    calc |1 + ∑ n ∈ Ioc 0 N, (μ n : ℝ) * fr n| ≤ |(1 : ℝ)| + |∑ n ∈ Ioc 0 N, (μ n : ℝ) * fr n| :=
          abs_add_le _ _
      _ ≤ 1 + (N - 1) := by rw [abs_one]; linarith
      _ = N := by ring
  rw [abs_mul, abs_of_pos hN0] at h2
  have := le_of_mul_le_mul_left (h2.trans (le_of_eq (mul_one (N : ℝ)).symm)) hN0
  exact this


/-- `∑_{m ≤ N} d(m) = ∑_{k ≤ N} ⌊N/k⌋`. -/
theorem sum_card_divisors (N : ℕ) :
    ∑ m ∈ Ioc 0 N, (#m.divisors : ℝ) = ∑ k ∈ Ioc 0 N, ((N / k : ℕ) : ℝ) := by
  have := sum_mul_div (fun _ => (1 : ℝ)) N
  simp only [nsmul_eq_mul, mul_one, sum_const] at this
  rw [this]

lemma harmonic_eq (N : ℕ) : ((harmonic N : ℚ) : ℝ) = ∑ k ∈ Ioc 0 N, 1 / (k : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  have e : Icc 1 N = Ioc 0 N := by ext k; simp only [mem_Icc, mem_Ioc]; omega
  rw [e]
  simp only [one_div]

/-- **Dirichlet's divisor estimate** (weak form): `|∑_{m ≤ N} d(m) - N log N| ≤ N`. -/
theorem abs_sum_card_divisors_sub_le (N : ℕ) :
    |∑ m ∈ Ioc 0 N, (#m.divisors : ℝ) - N * Real.log N| ≤ N := by
  rw [sum_card_divisors]
  set H := ∑ k ∈ Ioc 0 N, 1 / (k : ℝ)
  have hH1 : Real.log (N + 1) ≤ H := by
    have := log_add_one_le_harmonic N
    rw [harmonic_eq] at this; push_cast at this; exact this
  have hH2 : H ≤ 1 + Real.log N := by
    have := harmonic_le_one_add_log N
    rw [harmonic_eq] at this; exact this
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlog : Real.log N ≤ Real.log (N + 1) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · exact Real.log_le_log (by exact_mod_cast h) (by linarith)
  have hup : ∑ k ∈ Ioc 0 N, ((N / k : ℕ) : ℝ) ≤ N * H := by
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [mul_one_div]; exact Nat.cast_div_le
  have hlo : N * H - N ≤ ∑ k ∈ Ioc 0 N, ((N / k : ℕ) : ℝ) := by
    have : N * H - N = ∑ k ∈ Ioc 0 N, ((N : ℝ) / k - 1) := by
      rw [sum_sub_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one,
        mul_sum]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      ring
    rw [this]
    refine sum_le_sum fun k hk => ?_
    rw [mem_Ioc] at hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.1
    have hb : (N : ℝ) < ((N / k : ℕ) : ℝ) * k + k := by exact_mod_cast Nat.lt_div_mul_add hk.1
    rw [div_sub_one hk0.ne', div_le_iff₀ hk0]
    linarith
  rw [abs_le]
  constructor <;> nlinarith

/-- `1/p ≤ -log(1 - 1/p) ≤ 1/p + 1/(p(p-1))` for `p ≥ 2`. -/
lemma neg_log_one_sub_bounds {p : ℝ} (hp : 2 ≤ p) :
    1 / p ≤ -Real.log (1 - 1 / p) ∧ -Real.log (1 - 1 / p) ≤ 1 / p + 1 / (p * (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have h1 : 0 < 1 - 1 / p := by
    have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp
    linarith
  constructor
  · have := Real.log_le_sub_one_of_pos h1
    linarith
  · rw [← Real.log_inv]
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
    have e : (1 - 1 / p)⁻¹ - 1 = 1 / p + 1 / (p * (p - 1)) := by
      have : p - 1 ≠ 0 := by linarith
      field_simp
      ring
    linarith

lemma sum_inv_mul_pred_le (N : ℕ) :
    ∑ p ∈ primesLE N, 1 / ((p : ℝ) * (p - 1)) ≤ 1 := by
  have hsub : primesLE N ⊆ Ico 2 (N + 2) := by
    intro p hp; rw [mem_primesLE] at hp; rw [mem_Ico]; exact ⟨hp.2.two_le, by omega⟩
  have hnn : ∀ n ∈ Ico 2 (N + 2), n ∉ primesLE N → 0 ≤ 1 / ((n : ℝ) * (n - 1)) := by
    intro n hn _
    rw [mem_Ico] at hn
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn.1
    have : 0 ≤ (n : ℝ) * (n - 1) := by nlinarith
    positivity
  refine (sum_le_sum_of_subset_of_nonneg hsub hnn).trans ?_
  have ht := Mertens.tele (fun n => -(1 / ((n : ℝ) - 1))) (N + 2) (by omega)
  have e : ∑ n ∈ Ico 2 (N + 2), 1 / ((n : ℝ) * (n - 1)) =
      ∑ n ∈ Ico 2 (N + 2), (-(1 / (((n + 1 : ℕ) : ℝ) - 1)) - -(1 / ((n : ℝ) - 1))) := by
    refine sum_congr rfl fun n hn => ?_
    rw [mem_Ico] at hn
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.1
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    have : (n : ℝ) ≠ 0 := by linarith
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring
  rw [e, ht]
  have : 0 ≤ 1 / (((N + 2 : ℕ) : ℝ) - 1) := by
    have : (2 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ N + 2)
    have : 0 < ((N + 2 : ℕ) : ℝ) - 1 := by linarith
    positivity
  norm_num
  linarith

/-- **Mertens' third theorem**, logarithmic form: for `N ≥ 2`,
`|∑_{p ≤ N} -log(1 - 1/p) - log log N| ≤ 12`. -/
theorem abs_sum_neg_log_sub_log_log_le (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ primesLE N, -Real.log (1 - 1 / (p : ℝ)) - Real.log (Real.log N)| ≤ 12 := by
  have h2 := Mertens.abs_sum_inv_sub_log_log_le N hN
  have hT := sum_inv_mul_pred_le N
  have hlo : ∑ p ∈ primesLE N, 1 / (p : ℝ) ≤ ∑ p ∈ primesLE N, -Real.log (1 - 1 / (p : ℝ)) :=
    sum_le_sum fun p hp => by
      rw [mem_primesLE] at hp
      exact (neg_log_one_sub_bounds (by exact_mod_cast hp.2.two_le)).1
  have hup : ∑ p ∈ primesLE N, -Real.log (1 - 1 / (p : ℝ)) ≤
      ∑ p ∈ primesLE N, 1 / (p : ℝ) + ∑ p ∈ primesLE N, 1 / ((p : ℝ) * (p - 1)) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun p hp => by
      rw [mem_primesLE] at hp
      exact (neg_log_one_sub_bounds (by exact_mod_cast hp.2.two_le)).2
  rw [abs_le] at h2 ⊢
  constructor <;> linarith

/-- **Mertens' third theorem**, product form: for `N ≥ 2`,
`e^{-12} ≤ log N · ∏_{p ≤ N} (1 - 1/p) ≤ e^{12}`. -/
theorem exp_bounds_log_mul_prod (N : ℕ) (hN : 2 ≤ N) :
    Real.exp (-12) ≤ Real.log N * ∏ p ∈ primesLE N, (1 - 1 / (p : ℝ)) ∧
      Real.log N * ∏ p ∈ primesLE N, (1 - 1 / (p : ℝ)) ≤ Real.exp 12 := by
  have hpos : ∀ p ∈ primesLE N, 0 < 1 - 1 / (p : ℝ) := by
    intro p hp
    rw [mem_primesLE] at hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2
    linarith
  have hQ : 0 < ∏ p ∈ primesLE N, (1 - 1 / (p : ℝ)) := prod_pos hpos
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hX : 0 < Real.log N * ∏ p ∈ primesLE N, (1 - 1 / (p : ℝ)) := mul_pos hlogN hQ
  have hlogX : Real.log (Real.log N * ∏ p ∈ primesLE N, (1 - 1 / (p : ℝ))) =
      Real.log (Real.log N) - ∑ p ∈ primesLE N, -Real.log (1 - 1 / (p : ℝ)) := by
    rw [Real.log_mul hlogN.ne' hQ.ne', Real.log_prod (fun p hp => (hpos p hp).ne'),
      sum_neg_distrib]
    ring
  have h := abs_sum_neg_log_sub_log_log_le N hN
  rw [abs_le] at h
  rw [← Real.exp_log hX, hlogX]
  constructor
  · exact Real.exp_le_exp.mpr (by linarith)
  · exact Real.exp_le_exp.mpr (by linarith)

end ElementaryEstimates
