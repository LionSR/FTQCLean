/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.WintnerMean
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Dedekind's `ψ` function and `∑ μ(d)²/d^k = ζ(k)/ζ(2k)`

* `DedekindPsi.tsum_Q_mul_zeta`: `(∑ μ(d)²/d^k) ζ(2k) = ζ(k)` for `k ≥ 2`, via the Euler
  product `∏_p (1 + p^{-k}) (1 - p^{-2k})^{-1} = ∏_p (1 - p^{-k})^{-1}`;
* `DedekindPsi.tsum_Q_two`: `∑ μ(d)²/d² = ζ(2)/ζ(4) = 15/π²`;
* `DedekindPsi.tendsto_mean_psi_div`: the mean of `ψ(n)/n = ∑_{d ∣ n} μ(d)²/d` tends to
  `15/π²` (`WintnerMean.tendsto_mean`).
-/

open Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace DedekindPsi

/-- **Dedekind's ψ function** `ψ(n) = ∑_{d ∣ n} μ(d)² n/d = n ∏_{p ∣ n} (1 + 1/p)`. -/
def psi (n : ℕ) : ℕ := ∑ d ∈ n.divisors, (μ d).natAbs ^ 2 * (n / d)

/-- `Q_k(d) = μ(d)² / d^k`. -/
noncomputable def Q (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => (μ d : ℝ) ^ 2 / (d : ℝ) ^ k, by simp⟩

lemma Q_apply (k d : ℕ) : Q k d = (μ d : ℝ) ^ 2 / (d : ℝ) ^ k := rfl

lemma psi_div_eq (n : ℕ) : (psi n : ℝ) / n = ∑ d ∈ n.divisors, Q 1 d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [psi]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [psi, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hdn := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [Q_apply, pow_one, Nat.cast_mul, Nat.cast_div hdn hd0, Nat.cast_pow, Nat.cast_natAbs,
    Int.cast_abs, sq_abs]
  field_simp

lemma isMultiplicative_Q (k : ℕ) : (Q k).IsMultiplicative := by
  refine ⟨by simp [Q_apply], fun {m n} hmn => ?_⟩
  rw [Q_apply, Q_apply, Q_apply, isMultiplicative_moebius.map_mul_of_coprime hmn]
  push_cast
  rw [mul_pow, mul_pow, div_mul_div_comm]

lemma abs_Q_le (k d : ℕ) : |Q k d| ≤ 1 / (d : ℝ) ^ k := by
  rw [Q_apply, abs_of_nonneg (by positivity)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
  nlinarith [abs_nonneg (μ d : ℝ), sq_abs (μ d : ℝ)]

lemma summable_norm_Q {k : ℕ} (hk : 2 ≤ k) : Summable fun d => ‖Q k d‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun d => by rw [Real.norm_eq_abs]; exact abs_Q_le k d) (KFreeDensity.summable_inv_pow hk)

lemma tsum_Q_prime_pow {k : ℕ} {p : ℕ} (hp : p.Prime) :
    ∑' e, Q k (p ^ e) = 1 + 1 / (p : ℝ) ^ k := by
  rw [tsum_eq_sum (s := range 2)]
  · rw [sum_range_succ, sum_range_one, Q_apply, Q_apply, pow_zero, pow_one,
      moebius_apply_prime hp]
    simp
  · intro e he
    rw [mem_range, not_lt] at he
    rw [Q_apply, moebius_apply_prime_pow hp (by omega),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    simp

lemma euler_factor {y : ℂ} (hy : y ≠ 0) (h1 : y - 1 ≠ 0) (h2 : y ^ 2 - 1 ≠ 0) :
    (1 + 1 / y) * (1 - (y ^ 2)⁻¹)⁻¹ = (1 - y⁻¹)⁻¹ := by
  have e : ∀ z : ℂ, z ≠ 0 → z - 1 ≠ 0 → (1 - z⁻¹)⁻¹ = z / (z - 1) := fun z hz hz1 => by
    rw [inv_eq_iff_eq_inv, inv_div]
    field_simp
  rw [e _ (pow_ne_zero 2 hy) h2, e _ hy h1, one_add_div hy, div_mul_div_comm,
    div_eq_div_iff (mul_ne_zero hy h2) h1]
  ring

/-- `(∑ μ(d)²/d^k) ζ(2k) = ζ(k)` for `k ≥ 2`. -/
theorem tsum_Q_mul_zeta {k : ℕ} (hk : 2 ≤ k) :
    ((∑' d, Q k d : ℝ) : ℂ) * riemannZeta (2 * k : ℕ) = riemannZeta k := by
  have hs1 : 1 < ((k : ℕ) : ℂ).re := by rw [Complex.natCast_re]; exact_mod_cast hk
  have hs2 : 1 < ((2 * k : ℕ) : ℂ).re := by rw [Complex.natCast_re]; exact_mod_cast (by omega)
  have hQ : HasProd (fun p : Nat.Primes => 1 + 1 / (p : ℝ) ^ k) (∑' d, Q k d) :=
    ((isMultiplicative_Q k).eulerProduct_hasProd (summable_norm_Q hk)).congr_fun fun p =>
      (tsum_Q_prime_pow p.prop).symm
  have h1 := (hQ.map Complex.ofRealHom Complex.continuous_ofReal).mul
    (riemannZeta_eulerProduct_hasProd hs2)
  refine h1.unique ((riemannZeta_eulerProduct_hasProd hs1).congr_fun fun p => ?_)
  have hp := p.prop
  have hne : ∀ j : ℕ, j ≠ 0 → (p : ℂ) ^ j - 1 ≠ 0 := fun j hj => by
    rw [sub_ne_zero]
    exact_mod_cast (Nat.one_lt_pow hj hp.one_lt).ne'
  simp only [Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.cpow_neg,
    Complex.cpow_natCast]
  push_cast
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have := euler_factor (y := (p : ℂ) ^ k) (pow_ne_zero k hp0) (hne k (by omega)) (by
    rw [← pow_mul]; exact hne _ (by omega))
  rw [← pow_mul, mul_comm k 2] at this
  exact this

/-- `∑ μ(d)²/d² = 15/π²`. -/
theorem tsum_Q_two : ∑' d, Q 2 d = 15 / Real.pi ^ 2 := by
  have h := tsum_Q_mul_zeta (le_refl 2)
  norm_num only [riemannZeta_two, riemannZeta_four] at h
  have h' : (∑' d, Q 2 d) * (Real.pi ^ 4 / 90) = Real.pi ^ 2 / 6 := by exact_mod_cast h
  have hπ : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have h2 : Real.pi ^ 2 * 6 * ((∑' d, Q 2 d) * Real.pi ^ 2) = Real.pi ^ 2 * 6 * 15 := by
    linear_combination 540 * h'
  rw [eq_div_iff hπ]
  exact mul_left_cancel₀ (mul_ne_zero hπ (by norm_num)) h2

/-- **The mean of Dedekind's ψ**: `(1/N) ∑_{n ≤ N} ψ(n)/n → 15/π²`. -/
theorem tendsto_mean_psi_div :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 N, (psi n : ℝ) / n) / N) atTop
      (𝓝 (15 / Real.pi ^ 2)) := by
  have hs : Summable fun d : ℕ => |Q 1 d| / d := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun d => ?_)
      (summable_norm_Q (le_refl 2))
    rw [Real.norm_eq_abs, abs_of_nonneg (by rw [Q_apply]; positivity),
      abs_of_nonneg (by rw [Q_apply]; positivity), Q_apply, Q_apply, div_div, pow_one, ← sq]
  have h := WintnerMean.tendsto_mean hs
  have e : ∑' d : ℕ, Q 1 d / d = 15 / Real.pi ^ 2 := by
    rw [← tsum_Q_two]
    exact tsum_congr fun d => by rw [Q_apply, Q_apply, div_div, pow_one, ← sq]
  rw [e] at h
  exact h.congr fun N => by simp_rw [psi_div_eq]

end DedekindPsi
