/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.CoprimeTuples
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.ZetaValues

/-!
# Mean values of `n/φ(n)` and `σ(n)/n` (Wintner's theorem)

* `WintnerMean.tendsto_mean`: if `∑ |g(d)|/d < ∞` then the mean of `f(n) = ∑_{d ∣ n} g(d)` over
  `n ≤ N` tends to `∑ g(d)/d` (Tannery's theorem applied to `∑_{d ≤ N} g(d) ⌊N/d⌋ / N`).
* `WintnerMean.le_two_mul_totient_sq`: `n ≤ 2 φ(n)²`.
* `WintnerMean.div_totient_eq`: `n/φ(n) = ∑_{d ∣ n} μ(d)²/φ(d)`.
* `WintnerMean.tendsto_mean_div_totient_zeta`: **Landau's theorem**: the mean of `n/φ(n)` tends to
  `ζ(2) ζ(3) / ζ(6)`, using the Euler product
  `∑ μ(d)²/(d φ(d)) = ∏_p (1 + 1/(p(p-1))) = ζ(2) ζ(3)/ζ(6)` (`tsum_G_mul_zeta_six`).
* `WintnerMean.tendsto_mean_sigma_div`: the mean of `σ(n)/n` tends to `π²/6`.
-/

open Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.sigma

namespace WintnerMean

/-- `∑_{n ≤ N} ∑_{d ∣ n} g(d) = ∑_{d ≤ N} g(d) ⌊N/d⌋`. -/
lemma sum_sum_divisors (g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, g d = ∑ d ∈ Ioc 0 N, g d * ((N / d : ℕ) : ℝ) := by
  have h1 : ∀ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, g d =
      ∑ d ∈ Ioc 0 N, if d ∣ n then g d else 0 := by
    intro n hn
    rw [mem_Ioc] at hn
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨h, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h hn.1, (Nat.le_of_dvd hn.1 h).trans hn.2⟩, h⟩
    · rintro ⟨-, h⟩; exact ⟨h, hn.1.ne'⟩
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

/-- **Wintner's mean value theorem** (elementary form): if `∑ |g(d)|/d < ∞`, then the mean of
`f(n) = ∑_{d ∣ n} g(d)` over `n ≤ N` tends to `∑ g(d)/d`. -/
theorem tendsto_mean {g : ℕ → ℝ} (hg : Summable fun d => |g d| / d) :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, g d) / N) atTop
      (𝓝 (∑' d, g d / d)) := by
  have h := tendsto_tsum_of_dominated_convergence (f := fun N d => g d * ((N / d : ℕ) : ℝ) / N)
    hg (fun d => by
      have := (CoprimeTuples.tendsto_div_div d).const_mul (g d)
      rw [mul_one_div] at this
      exact this.congr fun N => by ring)
    (Eventually.of_forall fun N d => by
      rw [Real.norm_eq_abs, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast]
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp only [Nat.zero_div, CharP.cast_eq_zero, mul_zero, div_zero]
        positivity
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      rw [div_le_iff₀ hN0, div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le (abs_nonneg _))
  refine h.congr fun N => ?_
  rw [sum_sum_divisors, sum_div, tsum_eq_sum (s := Ioc 0 N)]
  intro d hd
  rw [mem_Ioc, not_and_or, not_lt, not_le, Nat.le_zero] at hd
  rcases hd with rfl | hd
  · simp
  · rw [Nat.div_eq_of_lt hd]; simp

/-- For odd `n`, `n ≤ φ(n)²`. -/
lemma le_totient_sq_of_odd : ∀ n : ℕ, Odd n → n ≤ Nat.totient n ^ 2 := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hodd
    have hp3 : 3 ≤ p := by
      rcases hp.eq_two_or_odd' with h | h
      · subst h
        exact absurd hodd (by
          rw [Nat.not_odd_iff_even]; exact (Nat.even_pow' hk.ne').2 even_two)
      · have := hp.two_le
        rcases h with ⟨r, hr⟩; omega
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp, mul_pow, ← pow_mul, pow_succ]
    have h1 : p ≤ (p - 1) ^ 2 := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
    have h2 : p ^ j ≤ p ^ (j * 2) := Nat.pow_le_pow_right hp.pos (by omega)
    exact Nat.mul_le_mul h2 h1
  | zero => intro _; simp
  | one => intro _; simp
  | coprime a b _ _ hab iha ihb =>
    intro hodd
    rw [Nat.totient_mul hab, mul_pow]
    exact Nat.mul_le_mul (iha (Nat.Odd.of_mul_left hodd)) (ihb (Nat.Odd.of_mul_right hodd))

/-- `n ≤ 2 φ(n)²`. -/
lemma le_two_mul_totient_sq (n : ℕ) : n ≤ 2 * Nat.totient n ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hcop : Nat.Coprime (2 ^ a) m :=
    Nat.Coprime.pow_left a (Nat.coprime_two_left.2 hm)
  rw [Nat.totient_mul hcop, mul_pow, ← mul_assoc]
  refine Nat.mul_le_mul ?_ (le_totient_sq_of_odd m hm)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 1 := ⟨a - 1, by omega⟩
  rw [Nat.totient_prime_pow_succ Nat.prime_two, Nat.add_one_sub_one, mul_one, ← pow_mul,
    pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- `g(d) = μ(d)² / φ(d)`. -/
noncomputable def g : ArithmeticFunction ℝ := ⟨fun d => (μ d : ℝ) ^ 2 / Nat.totient d, by simp⟩

/-- `h(n) = n / φ(n)`. -/
noncomputable def h : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ) / Nat.totient n, by simp⟩

lemma g_apply (d : ℕ) : g d = (μ d : ℝ) ^ 2 / Nat.totient d := rfl

lemma h_apply (n : ℕ) : h n = (n : ℝ) / Nat.totient n := rfl

lemma isMultiplicative_g : g.IsMultiplicative := by
  refine ⟨by simp [g_apply], fun {m n} hmn => ?_⟩
  rw [g_apply, g_apply, g_apply, isMultiplicative_moebius.map_mul_of_coprime hmn,
    Nat.totient_mul hmn]
  push_cast
  ring

lemma isMultiplicative_h : h.IsMultiplicative := by
  refine ⟨by simp [h_apply], fun {m n} hmn => ?_⟩
  rw [h_apply, h_apply, h_apply, Nat.totient_mul hmn]
  push_cast
  ring

lemma g_mul_zeta : g * ↑ζ = h := by
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (isMultiplicative_g.mul isMultiplicative_zeta.natCast) _ isMultiplicative_h).2 ?_
  intro p i hp
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [g_apply, h_apply]
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hz : ∀ j ∈ range k, g (p ^ (j + 1 + 1)) = 0 := fun j _ => by
    rw [g_apply, moebius_apply_prime_pow hp (by omega), ite_eq_right_of_eq_false _ _
      (eq_false (by omega))]
    simp
  rw [sum_range_succ', sum_range_succ', sum_eq_zero hz, h_apply,
    Nat.totient_prime_pow_succ hp, g_apply, g_apply, pow_zero, pow_one,
    moebius_apply_prime hp, Nat.totient_prime hp, moebius_apply_one, Nat.totient_one]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hc : ((p - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub hp.one_le]; simp
  push_cast
  rw [hc]
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  have : (p : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-- `n/φ(n) = ∑_{d ∣ n} μ(d)²/φ(d)`. -/
lemma div_totient_eq (n : ℕ) :
    (n : ℝ) / Nat.totient n = ∑ d ∈ n.divisors, (μ d : ℝ) ^ 2 / Nat.totient d := by
  have := congrArg (fun f : ArithmeticFunction ℝ => f n) g_mul_zeta
  simp only [coe_mul_zeta_apply] at this
  rw [← h_apply, ← this]
  rfl

lemma g_div_le (d : ℕ) : |g d| / d ≤ Real.sqrt 2 * ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hφ0 : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.2 hd
  have hsq : Real.sqrt d ≤ Real.sqrt 2 * Nat.totient d := by
    have h1 : (d : ℝ) ≤ 2 * (Nat.totient d : ℝ) ^ 2 := by exact_mod_cast le_two_mul_totient_sq d
    calc Real.sqrt d ≤ Real.sqrt (2 * (Nat.totient d : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt 2 * Nat.totient d := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hφ0.le]
  have hpow : (d : ℝ) ^ (3 / 2 : ℝ) = d * Real.sqrt d := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hd0.le (by norm_num)]
    norm_num
  have hμ : (μ d : ℝ) ^ 2 ≤ 1 := by
    have : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
    nlinarith [abs_nonneg (μ d : ℝ), sq_abs (μ d : ℝ)]
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  rw [g_apply, abs_of_nonneg (by positivity), hpow, div_div, div_le_iff₀ (by positivity)]
  rw [mul_inv, ← mul_assoc]
  calc (μ d : ℝ) ^ 2 ≤ 1 := hμ
    _ = Real.sqrt d * (Real.sqrt d)⁻¹ := (mul_inv_cancel₀ hs0.ne').symm
    _ ≤ Real.sqrt 2 * Nat.totient d * (Real.sqrt d)⁻¹ :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = Real.sqrt 2 * ((d : ℝ)⁻¹ * (Real.sqrt d)⁻¹) * Nat.totient d * d := by
        field_simp

lemma summable_g_div : Summable fun d => |g d| / d := by
  refine Summable.of_nonneg_of_le (fun d => by positivity) g_div_le ?_
  exact (Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _

/-- **Landau**: the mean of `n/φ(n)` over `n ≤ N` tends to `∑ μ(d)²/(d φ(d))`. -/
theorem tendsto_mean_div_totient :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, (n : ℝ) / Nat.totient n) / N) atTop
      (𝓝 (∑' d, g d / d)) := by
  refine (tendsto_mean summable_g_div).congr fun N => ?_
  simp_rw [div_totient_eq, g_apply]

/-- `G(d) = μ(d)² / (d φ(d))`. -/
noncomputable def G : ArithmeticFunction ℝ := ⟨fun d => g d / d, by simp⟩

lemma G_apply (d : ℕ) : G d = g d / d := rfl

lemma isMultiplicative_G : G.IsMultiplicative := by
  refine ⟨by simp [G_apply, isMultiplicative_g.map_one], fun {m n} hmn => ?_⟩
  rw [G_apply, G_apply, G_apply, isMultiplicative_g.map_mul_of_coprime hmn, Nat.cast_mul,
    div_mul_div_comm]

lemma summable_norm_G : Summable fun d => ‖G d‖ := by
  refine summable_g_div.congr fun d => ?_
  rw [Real.norm_eq_abs, G_apply, abs_div, Nat.abs_cast]

lemma g_prime_pow {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) : g (p ^ e) = 0 := by
  rw [g_apply, moebius_apply_prime_pow hp (by omega),
    ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  simp

lemma tsum_G_prime_pow {p : ℕ} (hp : p.Prime) :
    ∑' e, G (p ^ e) = 1 + 1 / (((p : ℝ) - 1) * p) := by
  rw [tsum_eq_sum (s := range 2)]
  · rw [sum_range_succ, sum_range_one, G_apply, G_apply, pow_zero, pow_one,
      isMultiplicative_g.map_one, g_apply, moebius_apply_prime hp, Nat.totient_prime hp,
      Nat.cast_sub hp.one_le]
    simp only [Nat.cast_one, div_one, Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_one_sq]
    rw [div_div]
  · intro e he
    rw [mem_range, not_lt] at he
    rw [G_apply, g_prime_pow hp he, zero_div]

lemma hasProd_G :
    HasProd (fun p : Nat.Primes => 1 + 1 / (((p : ℝ) - 1) * p)) (∑' d, G d) := by
  exact (isMultiplicative_G.eulerProduct_hasProd summable_norm_G).congr_fun fun p =>
    (tsum_G_prime_pow p.prop).symm

lemma euler_factor {x : ℂ} (h0 : x ≠ 0) (h1 : x - 1 ≠ 0) (h2 : x ^ 2 - 1 ≠ 0)
    (h3 : x ^ 3 - 1 ≠ 0) (h6 : x ^ 6 - 1 ≠ 0) :
    (1 + 1 / ((x - 1) * x)) * (1 - (x ^ 6)⁻¹)⁻¹ = (1 - (x ^ 2)⁻¹)⁻¹ * (1 - (x ^ 3)⁻¹)⁻¹ := by
  have e : ∀ k : ℕ, x ^ k - 1 ≠ 0 → (1 - (x ^ k)⁻¹)⁻¹ = x ^ k / (x ^ k - 1) := fun k hk => by
    rw [inv_eq_iff_eq_inv, inv_div]
    field_simp
  rw [e 6 h6, e 2 h2, e 3 h3, one_add_div (mul_ne_zero h1 h0), div_mul_div_comm,
    div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero h1 h0) h6) (mul_ne_zero h2 h3)]
  ring

/-- **Landau's constant**: `∑ μ(d)²/(d φ(d)) = ζ(2) ζ(3) / ζ(6)`, in the form
`(∑ μ(d)²/(d φ(d))) ζ(6) = ζ(2) ζ(3)`. -/
theorem tsum_G_mul_zeta_six :
    ((∑' d, G d : ℝ) : ℂ) * riemannZeta 6 = riemannZeta 2 * riemannZeta 3 := by
  have h1 := (hasProd_G.map Complex.ofRealHom Complex.continuous_ofReal).mul
    (riemannZeta_eulerProduct_hasProd (s := 6) (by norm_num))
  have h2 := (riemannZeta_eulerProduct_hasProd (s := 2) (by norm_num)).mul
    (riemannZeta_eulerProduct_hasProd (s := 3) (by norm_num))
  refine h1.unique (h2.congr_fun fun p => ?_)
  have hp := p.prop
  have hx0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hne : ∀ k : ℕ, k ≠ 0 → (p : ℂ) ^ k - 1 ≠ 0 := fun k hk => by
    rw [sub_ne_zero]
    exact_mod_cast (Nat.one_lt_pow hk hp.one_lt).ne'
  have hx1 : (p : ℂ) - 1 ≠ 0 := by simpa using hne 1 one_ne_zero
  simp only [Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.cpow_neg,
    Complex.cpow_ofNat]
  push_cast
  exact euler_factor hx0 hx1 (hne 2 (by norm_num)) (hne 3 (by norm_num)) (hne 6 (by norm_num))

/-- The mean of `n/φ(n)` tends to `ζ(2) ζ(3) / ζ(6)`. -/
theorem tendsto_mean_div_totient_zeta :
    Tendsto (fun N : ℕ => Complex.ofReal ((∑ n ∈ Ioc 0 N, (n : ℝ) / Nat.totient n) / N)) atTop
      (𝓝 (riemannZeta 2 * riemannZeta 3 / riemannZeta 6)) := by
  have hz : riemannZeta 6 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  rw [← tsum_G_mul_zeta_six, mul_div_cancel_right₀ _ hz]
  exact (Complex.continuous_ofReal.tendsto _).comp tendsto_mean_div_totient

lemma sigma_div_eq (n : ℕ) : (σ 1 n : ℝ) / n = ∑ d ∈ n.divisors, 1 / (d : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [sigma_one_apply, Nat.cast_sum, sum_div, ← Nat.sum_div_divisors n (fun d => 1 / (d : ℝ))]
  refine sum_congr rfl fun d hd => ?_
  have hdn := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_div hdn hd0, one_div_div]

/-- The mean of `σ(n)/n` over `n ≤ N` tends to `ζ(2) = π²/6`. -/
theorem tendsto_mean_sigma_div :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, (σ 1 n : ℝ) / n) / N) atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  have hs : Summable fun d : ℕ => |1 / (d : ℝ)| / d := by
    refine (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)).congr fun d => ?_
    rw [abs_of_nonneg (by positivity), div_div, sq]
  have h := tendsto_mean hs
  have e : ∑' d : ℕ, 1 / (d : ℝ) / d = Real.pi ^ 2 / 6 := by
    rw [← hasSum_zeta_two.tsum_eq]
    exact tsum_congr fun d => by rw [div_div, sq]
  rw [e] at h
  exact h.congr fun N => by simp_rw [sigma_div_eq]

end WintnerMean
