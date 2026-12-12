/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.GoldbachSieve
import FTQCLean.ForMathlib.Combinatorics.SchnirelmannTheorem
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.Order.Chebyshev

/-!
# Schnirelmann's theorem: every integer is a sum of boundedly many primes

We prove (`SchnirelmannGoldbach.schnirelmann_goldbach`) that there is a constant `C` such that
every integer `n ≥ 2` is a sum of at most `C` primes (Schnirelmann, 1930).

## Proof

Let `G(K)` count representations `K = p + q`, `p ≤ q` (`GoldbachSieve.G`).

* **First moment** (`sum_G_ge`): pairs of primes `p ≤ q ≤ X/2` give `∑_{K ≤ X} G(K) ≥ π(X/2)²/2`,
  and Chebyshev's bound `π(n) ≥ n / (3 log n)` gives `∑_{K ≤ X} G(K) ≥ X² / (162 log² X)`.
* **Second moment** (`sum_G_sq_le`): the Selberg sieve bound
  `G(K) ≪ H(2K)² K / log² K + √K` (`GoldbachSieve.G_le_log_sq`), with `H(n) = ∏_{p ∣ n}(1 + 1/p)`,
  and the moment bound `∑_{K ≤ X} H(2K)⁴ ≤ 2 e³⁰ X` (`sum_H_pow_four_le`; expand
  `H⁴ ≤ ∏ (1 + 15/p)` over squarefree divisors) give `∑_{K ≤ X} G(K)² ≪ X³ / log⁴ X`.
* **Cauchy–Schwarz** (`card_goldbach_ge`): a positive proportion `c > 0` of `K ≤ X` are sums of
  two primes, for `X ≥ 300`.
* Hence `{0, 1} ∪ (P + P)` has positive Schnirelmann density (`density_pos`), and
  Schnirelmann's density theorem (`SchnirelmannThm.exists_nsmul_eq_univ`) makes it an additive
  basis of some order `k`. Ones are absorbed into a final sum of twos and threes.
-/

open Finset Real
open scoped Pointwise

namespace SchnirelmannGoldbach

open GoldbachSieve

lemma one_add_pow_four_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (1 + x) ^ 4 ≤ 1 + 15 * x := by
  have h2 : x ^ 2 ≤ x := by nlinarith
  have h3 : x ^ 3 ≤ x := by nlinarith
  have h4 : x ^ 4 ≤ x := by nlinarith
  nlinarith

lemma H_pow_four_le (n : ℕ) : H n ^ 4 ≤ ∏ p ∈ n.primeFactors, (1 + 15 / (p : ℝ)) := by
  rw [H, ← prod_pow]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have := one_add_pow_four_le (x := 1 / (p : ℝ)) (by positivity) (by rw [div_le_one] <;> linarith)
  calc (1 + 1 / (p : ℝ)) ^ 4 ≤ 1 + 15 * (1 / p) := this
    _ = 1 + 15 / p := by ring

lemma card_dvd_two_mul_le (X d : ℕ) :
    (#{K ∈ Icc 1 X | d ∣ 2 * K} : ℝ) ≤ 2 * X / d := by
  have h1 : #{K ∈ Icc 1 X | d ∣ 2 * K} ≤ #{m ∈ Ioc 0 (2 * X) | d ∣ m} := by
    refine card_le_card_of_injOn (fun K => 2 * K) (fun K hK => ?_) fun a _ b _ h => by
      simpa using h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc, mem_Ioc] at hK ⊢
    exact ⟨⟨by omega, by omega⟩, hK.2⟩
  rw [Nat.Ioc_filter_dvd_card_eq_div] at h1
  calc (#{K ∈ Icc 1 X | d ∣ 2 * K} : ℝ) ≤ ((2 * X / d : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ ((2 * X : ℕ) : ℝ) / d := Nat.cast_div_le
    _ = 2 * X / d := by push_cast; ring

/-- **The fourth moment of `H(2K)` is linear**: `∑_{K ≤ X} H(2K)⁴ ≤ 2 e³⁰ X`. -/
theorem sum_H_pow_four_le (X : ℕ) :
    ∑ K ∈ Icc 1 X, H (2 * K) ^ 4 ≤ 2 * exp 30 * X := by
  classical
  set Q := {p ∈ range (2 * X + 1) | p.Prime}
  set f : Finset ℕ → ℝ := fun T => ∏ p ∈ T, (15 / (p : ℝ))
  have hf0 : ∀ T, 0 ≤ f T := fun T => prod_nonneg fun _ _ => by positivity
  have step : ∀ K ∈ Icc 1 X, H (2 * K) ^ 4 ≤
      ∑ T ∈ Q.powerset, if (∏ p ∈ T, p) ∣ 2 * K then f T else 0 := by
    intro K hK
    rw [mem_Icc] at hK
    refine (H_pow_four_le _).trans ?_
    rw [prod_one_add]
    calc ∑ T ∈ (2 * K).primeFactors.powerset, ∏ p ∈ T, (15 / (p : ℝ))
        = ∑ T ∈ (2 * K).primeFactors.powerset,
            if (∏ p ∈ T, p) ∣ 2 * K then f T else 0 := by
          refine sum_congr rfl fun T hT => ?_
          rw [mem_powerset] at hT
          rw [ite_eq_left_iff.mpr fun h => absurd ?_ h]
          exact (prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors
            (hT hp)).prime) fun p hp => Nat.dvd_of_mem_primeFactors (hT hp))
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T _ _ => by
            split_ifs <;> simp [hf0]
          rw [mem_powerset] at hT ⊢
          intro p hp
          have := hT hp
          simp only [Q, mem_filter, mem_range]
          refine ⟨?_, Nat.prime_of_mem_primeFactors this⟩
          have := Nat.le_of_mem_primeFactors this
          omega
  calc ∑ K ∈ Icc 1 X, H (2 * K) ^ 4
      ≤ ∑ K ∈ Icc 1 X, ∑ T ∈ Q.powerset, if (∏ p ∈ T, p) ∣ 2 * K then f T else 0 :=
        sum_le_sum step
    _ = ∑ T ∈ Q.powerset, f T * #{K ∈ Icc 1 X | (∏ p ∈ T, p) ∣ 2 * K} := by
        rw [sum_comm]
        refine sum_congr rfl fun T _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ T ∈ Q.powerset, f T * (2 * X / ((∏ p ∈ T, p : ℕ) : ℝ)) := by
        refine sum_le_sum fun T hT => mul_le_mul_of_nonneg_left ?_ (hf0 T)
        exact card_dvd_two_mul_le X _
    _ = 2 * X * ∑ T ∈ Q.powerset, ∏ p ∈ T, (15 / (p : ℝ) ^ 2) := by
        rw [mul_sum]
        refine sum_congr rfl fun T _ => ?_
        simp only [f]
        push_cast
        rw [mul_div_assoc', mul_comm, mul_div_assoc, ← prod_div_distrib]
        congr 1
        refine prod_congr rfl fun p _ => ?_
        ring
    _ = 2 * X * ∏ p ∈ Q, (1 + 15 / (p : ℝ) ^ 2) := by rw [prod_one_add]
    _ ≤ 2 * X * exp (∑ p ∈ Q, 15 / (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (prod_one_add_le_exp_sum _ fun _ => by positivity)
          (by positivity)
    _ ≤ 2 * X * exp 30 := by
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
        have hsub : Q ⊆ Icc 1 (2 * X) := by
          intro p hp
          simp only [Q, mem_filter, mem_range] at hp
          rw [mem_Icc]; exact ⟨hp.2.one_lt.le, by omega⟩
        calc ∑ p ∈ Q, 15 / (p : ℝ) ^ 2 = 15 * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
              rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
          _ ≤ 15 * ∑ p ∈ Icc 1 (2 * X), 1 / (p : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
                fun _ _ _ => by positivity) (by norm_num)
          _ ≤ 15 * 2 := mul_le_mul_of_nonneg_left (BrunTitchmarsh.sum_inv_sq_le _) (by norm_num)
          _ = 30 := by norm_num
    _ = 2 * exp 30 * X := by ring

lemma G_eq (K : ℕ) : G K = #{p ∈ range (K / 2 + 1) | p.Prime ∧ (K - p).Prime} := rfl

lemma G_le_trivial (K : ℕ) : G K ≤ K / 2 + 1 := by
  rw [G_eq]; exact (card_filter_le _ _).trans (by simp)

/-- `π(X/2)² ≤ 2 ∑_{K ≤ X} G(K)`: pairs of primes `p ≤ q ≤ X/2` give representations. -/
lemma card_primes_sq_le (X : ℕ) :
    #{p ∈ range (X / 2 + 1) | p.Prime} ^ 2 ≤ 2 * ∑ K ∈ Icc 1 X, G K := by
  classical
  set S := {p ∈ range (X / 2 + 1) | p.Prime}
  set T := {x ∈ S ×ˢ S | x.1 ≤ x.2}
  have hS : ∀ p ∈ S, 2 ≤ p ∧ p ≤ X / 2 := by
    intro p hp
    simp only [S, mem_filter, mem_range] at hp
    exact ⟨hp.2.two_le, by omega⟩
  have h1 : #S ^ 2 ≤ 2 * #T := by
    have hsplit := card_filter_add_card_filter_not (s := S ×ˢ S) (fun x => x.1 ≤ x.2)
    have hle : #{x ∈ S ×ˢ S | ¬ x.1 ≤ x.2} ≤ #T := by
      refine card_le_card_of_injOn Prod.swap (fun x hx => ?_) fun a _ b _ h => by
        simpa using h
      simp only [T, coe_filter, Set.mem_ofPred_eq, mem_product, Prod.fst_swap,
        Prod.snd_swap] at hx ⊢
      exact ⟨⟨hx.1.2, hx.1.1⟩, by omega⟩
    rw [card_product] at hsplit
    have : #T = #{x ∈ S ×ˢ S | x.1 ≤ x.2} := rfl
    nlinarith
  have h2 : #T ≤ ∑ K ∈ Icc 1 X, G K := by
    have hmaps : ∀ x ∈ T, x.1 + x.2 ∈ Icc 1 X := by
      intro x hx
      simp only [T, mem_filter, mem_product] at hx
      have := hS _ hx.1.1
      have := hS _ hx.1.2
      rw [mem_Icc]; constructor <;> omega
    rw [card_eq_sum_card_fiberwise hmaps]
    refine sum_le_sum fun K _ => ?_
    rw [G_eq]
    refine card_le_card_of_injOn Prod.fst (fun x hx => ?_) fun a ha b hb h => ?_
    · simp only [T, coe_filter, Set.mem_ofPred_eq, mem_filter, mem_product, mem_range] at hx ⊢
      obtain ⟨⟨⟨hx1, hx2⟩, hle⟩, rfl⟩ := hx
      simp only [S, mem_filter] at hx1 hx2
      refine ⟨by omega, hx1.2, ?_⟩
      rw [Nat.add_sub_cancel_left]; exact hx2.2
    · simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
      refine Prod.ext h ?_
      have := ha.2; have := hb.2
      omega
  omega

/-- Chebyshev: `n / (3 log n) ≤ π(n)` for `n ≥ 100`. -/
lemma card_primes_ge (n : ℕ) (hn : 100 ≤ n) :
    (n : ℝ) / (3 * log n) ≤ #{p ∈ range (n + 1) | p.Prime} := by
  have hpi := Chebyshev.pi_ge n
  have he : (Nat.primeCounting n : ℝ) = #{p ∈ range (n + 1) | p.Prime} := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [he] at hpi
  have hn1 : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < log n := log_pos (by linarith)
  refine le_trans ?_ hpi
  have hsq : √((n : ℝ) + 1) ≤ 0.15 * n := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 0.15 * n)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hl := log_le_rpow_div (x := (n : ℝ) + 1) (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [← Real.sqrt_eq_rpow] at hl
  have h2 := log_two_gt_d9
  have e : √((n : ℝ) + 1) / (1 / 2) = 2 * √((n : ℝ) + 1) := by ring
  rw [e] at hl
  have hn2 : (n : ℝ) * 0.6931471803 < n * log 2 := mul_lt_mul_of_pos_left h2 (by linarith)
  have key : (n : ℝ) ≤ 3 * (n * log 2 - log (n + 1)) := by linarith
  rw [div_le_div_iff₀ (by positivity) hlog]
  nlinarith [mul_le_mul_of_nonneg_left key hlog.le]

/-- `∑_{K ≤ X} G(K) ≥ X² / (162 log² X)` for `X ≥ 300`. -/
lemma sum_G_ge (X : ℕ) (hX : 300 ≤ X) :
    (X : ℝ) ^ 2 / (162 * log X ^ 2) ≤ ∑ K ∈ Icc 1 X, (G K : ℝ) := by
  set n := X / 2
  have hn : 100 ≤ n := by omega
  have h1 := card_primes_ge n hn
  have h2 := card_primes_sq_le X
  have hX1 : (300 : ℝ) ≤ X := by exact_mod_cast hX
  have hn3 : (X : ℝ) / 3 ≤ n := by
    have : X ≤ 3 * n := by omega
    have : (X : ℝ) ≤ 3 * n := by exact_mod_cast this
    linarith
  have hnX : (n : ℝ) ≤ X := by exact_mod_cast Nat.div_le_self X 2
  have hn100 : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : log n ≤ log X := log_le_log (by linarith) hnX
  have hlogn0 : 0 < log n := log_pos (by linarith)
  have hP : (X : ℝ) / (9 * log X) ≤ #{p ∈ range (n + 1) | p.Prime} :=
    calc (X : ℝ) / (9 * log X) = (X / 3) / (3 * log X) := by ring
      _ ≤ n / (3 * log X) := div_le_div_of_nonneg_right hn3 (by positivity)
      _ ≤ n / (3 * log n) := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith)
      _ ≤ _ := h1
  have h2' : (#{p ∈ range (n + 1) | p.Prime} : ℝ) ^ 2 ≤ 2 * ∑ K ∈ Icc 1 X, (G K : ℝ) := by
    exact_mod_cast h2
  have h3 := pow_le_pow_left₀ (by positivity) hP 2
  have hlX : 0 < log X := log_pos (by linarith)
  calc (X : ℝ) ^ 2 / (162 * log X ^ 2) = ((X : ℝ) / (9 * log X)) ^ 2 / 2 := by
        field_simp; ring
    _ ≤ _ := by linarith

lemma log_pow_four_le {x : ℝ} (hx : 1 ≤ x) : log x ^ 4 ≤ 256 * x := by
  have hl := log_le_rpow_div (x := x) (by linarith) (by norm_num : (0 : ℝ) < 1 / 4)
  have h0 : 0 ≤ log x := log_nonneg hx
  have e : (x ^ ((1 : ℝ) / 4) / (1 / 4)) ^ 4 = 256 * x := by
    rw [div_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 4)), ← Real.rpow_mul (by linarith)]
    norm_num; ring
  calc log x ^ 4 ≤ (x ^ ((1 : ℝ) / 4) / (1 / 4)) ^ 4 := pow_le_pow_left₀ h0 hl 4
    _ = 256 * x := e

/-- Pointwise bound used for the second moment. -/
lemma G_sq_le (X K : ℕ) (hX : 4 ≤ X) (hK : K ∈ Icc 1 X) :
    (G K : ℝ) ^ 2 ≤ 2 * 12800 ^ 2 * H (2 * K) ^ 4 * X ^ 2 / log X ^ 4 + 166 * X := by
  rw [mem_Icc] at hK
  have hX4 : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hKX : (K : ℝ) ≤ X := by exact_mod_cast hK.2
  have hlX : 0 < log X := log_pos (by linarith)
  have hH := one_le_H (2 * K)
  have hfirst : 0 ≤ 2 * 12800 ^ 2 * H (2 * K) ^ 4 * X ^ 2 / log X ^ 4 := by positivity
  by_cases hsq : (X : ℝ) ≤ K ^ 2
  · have hK2 : 2 ≤ K := by
      by_contra h
      have : K ≤ 1 := by omega
      have : (K : ℝ) ≤ 1 := by exact_mod_cast this
      nlinarith
    have hK2' : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    have hG := G_le_log_sq K hK2
    have hlK : 0 < log K := log_pos (by linarith)
    have hlog : log X ≤ 2 * log K := by
      calc log X ≤ log ((K : ℝ) ^ 2) := log_le_log (by linarith) hsq
        _ = 2 * log K := by rw [Real.log_pow]; norm_num
    have ha : 3200 * H (2 * K) ^ 2 * K / log K ^ 2 ≤ 12800 * H (2 * K) ^ 2 * X / log X ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : log X ^ 2 ≤ 4 * log K ^ 2 := by nlinarith
      have h2 : 0 ≤ H (2 * K) ^ 2 := by positivity
      have h3 : (K : ℝ) * log X ^ 2 ≤ X * (4 * log K ^ 2) :=
        mul_le_mul hKX h1 (by positivity) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h3 h2]
    have hb : 9 * Real.sqrt K ≤ 9 * Real.sqrt X := by
      have := Real.sqrt_le_sqrt hKX; linarith
    set a := 12800 * H (2 * K) ^ 2 * X / log X ^ 2
    set b := 9 * Real.sqrt X
    have hGab : (G K : ℝ) ≤ a + b := by linarith
    have hG0 : (0 : ℝ) ≤ G K := Nat.cast_nonneg _
    have hab : (G K : ℝ) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
      have := pow_le_pow_left₀ hG0 hGab 2
      nlinarith [sq_nonneg (a - b)]
    have ha2 : a ^ 2 = 12800 ^ 2 * H (2 * K) ^ 4 * X ^ 2 / log X ^ 4 := by
      simp only [a]; field_simp
    have hb2 : b ^ 2 = 81 * X := by
      simp only [b]; rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
    rw [ha2, hb2] at hab
    have e : 2 * (12800 ^ 2 * H (2 * K) ^ 4 * X ^ 2 / log X ^ 4) =
        2 * 12800 ^ 2 * H (2 * K) ^ 4 * X ^ 2 / log X ^ 4 := by ring
    linarith
  · push Not at hsq
    have h1 : (G K : ℝ) ≤ K + 1 := by
      have := G_le_trivial K
      have : (G K : ℝ) ≤ (K / 2 + 1 : ℕ) := by exact_mod_cast this
      have h' : ((K / 2 + 1 : ℕ) : ℝ) ≤ K + 1 := by
        have : K / 2 + 1 ≤ K + 1 := by omega
        exact_mod_cast this
      linarith
    have hG0 : (0 : ℝ) ≤ G K := Nat.cast_nonneg _
    have := pow_le_pow_left₀ hG0 h1 2
    nlinarith

/-- **The second moment**: `∑_{K ≤ X} G(K)² ≤ 4 · 12800² e³⁰ X³ / log⁴ X + 166 X²`. -/
lemma sum_G_sq_le (X : ℕ) (hX : 4 ≤ X) :
    ∑ K ∈ Icc 1 X, (G K : ℝ) ^ 2 ≤
      4 * 12800 ^ 2 * exp 30 * X ^ 3 / log X ^ 4 + 166 * X ^ 2 := by
  have hX4 : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hlX : 0 < log X := log_pos (by linarith)
  calc ∑ K ∈ Icc 1 X, (G K : ℝ) ^ 2
      ≤ ∑ K ∈ Icc 1 X, (2 * 12800 ^ 2 * X ^ 2 / log X ^ 4 * H (2 * K) ^ 4 + 166 * X) :=
        sum_le_sum fun K hK => (G_sq_le X K hX hK).trans (le_of_eq (by ring))
    _ = 2 * 12800 ^ 2 * X ^ 2 / log X ^ 4 * ∑ K ∈ Icc 1 X, H (2 * K) ^ 4 + 166 * X * X := by
        rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul]
        push_cast; ring
    _ ≤ 2 * 12800 ^ 2 * X ^ 2 / log X ^ 4 * (2 * exp 30 * X) + 166 * X * X := by
        gcongr; exact sum_H_pow_four_le X
    _ = _ := by ring

/-- **Positive proportion of integers are sums of two primes**: for `X ≥ 300`, at least
`c X` integers `K ≤ X` have `G(K) > 0`, with
`c = 1 / (162² (4 · 12800² e³⁰ + 42496))`. -/
theorem card_goldbach_ge (X : ℕ) (hX : 300 ≤ X) :
    (X : ℝ) / (162 ^ 2 * (4 * 12800 ^ 2 * exp 30 + 42496)) ≤ #{K ∈ Icc 1 X | 0 < G K} := by
  set N : ℝ := (#{K ∈ Icc 1 X | 0 < G K} : ℝ)
  set B : ℝ := 4 * 12800 ^ 2 * exp 30 + 42496
  have hX1 : (300 : ℝ) ≤ X := by exact_mod_cast hX
  have hlX : 0 < log X := log_pos (by linarith)
  set L := log X
  have hs := sum_G_ge X hX
  have hq := sum_G_sq_le X (by omega)
  have hL4 := log_pow_four_le (x := X) (by linarith)
  -- Cauchy–Schwarz
  have hcs : (∑ K ∈ Icc 1 X, (G K : ℝ)) ^ 2 ≤ N * ∑ K ∈ Icc 1 X, (G K : ℝ) ^ 2 := by
    have e : ∑ K ∈ Icc 1 X, (G K : ℝ) = ∑ K ∈ Icc 1 X with 0 < G K, (G K : ℝ) :=
      (sum_filter_of_ne fun K _ h => Nat.pos_of_ne_zero (by exact_mod_cast h)).symm
    rw [e]
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hu : 0 < (X : ℝ) ^ 3 / L ^ 4 := by positivity
  have hq' : ∑ K ∈ Icc 1 X, (G K : ℝ) ^ 2 ≤ B * ((X : ℝ) ^ 3 / L ^ 4) := by
    have : 166 * (X : ℝ) ^ 2 ≤ 42496 * ((X : ℝ) ^ 3 / L ^ 4) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hL4 (show (0 : ℝ) ≤ 166 * X ^ 2 by positivity)
      nlinarith
    have e : 4 * 12800 ^ 2 * exp 30 * (X : ℝ) ^ 3 / L ^ 4 =
        4 * 12800 ^ 2 * exp 30 * ((X : ℝ) ^ 3 / L ^ 4) := by ring
    simp only [B]
    linarith
  have hs2 : ((X : ℝ) ^ 2 / (162 * L ^ 2)) ^ 2 ≤ (∑ K ∈ Icc 1 X, (G K : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hs 2
  have e1 : ((X : ℝ) ^ 2 / (162 * L ^ 2)) ^ 2 = X / 162 ^ 2 * ((X : ℝ) ^ 3 / L ^ 4) := by
    field_simp
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have key : X / 162 ^ 2 * ((X : ℝ) ^ 3 / L ^ 4) ≤ N * B * ((X : ℝ) ^ 3 / L ^ 4) := by
    rw [← e1, mul_assoc]
    exact hs2.trans (hcs.trans (mul_le_mul_of_nonneg_left hq' hN0))
  have key2 := le_of_mul_le_mul_right key hu
  have hB : 0 < B := by positivity
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- `{0, 1}` together with the sums of two primes. -/
def goldSet : Set ℕ := {n | n = 0 ∨ n = 1 ∨ 0 < G n}

/-- The set `{0, 1} ∪ (P + P)` has positive Schnirelmann density. -/
theorem density_pos [DecidablePred (· ∈ goldSet)] : 0 < schnirelmannDensity goldSet := by
  set c : ℝ := 1 / (162 ^ 2 * (4 * 12800 ^ 2 * exp 30 + 42496))
  have hc : 0 < c := by positivity
  have hc' : 0 < min c (1 / 300) := lt_min hc (by norm_num)
  refine hc'.trans_le (le_schnirelmannDensity_iff.mpr fun n hn => ?_)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn0]
  by_cases h : 300 ≤ n
  · have h1 := card_goldbach_ge n h
    have hsub : #{K ∈ Icc 1 n | 0 < G K} ≤ #{a ∈ Ioc 0 n | a ∈ goldSet} := by
      refine card_le_card fun K hK => ?_
      simp only [mem_filter, mem_Icc, mem_Ioc] at hK ⊢
      exact ⟨⟨by omega, hK.1.2⟩, Or.inr (Or.inr hK.2)⟩
    calc min c (1 / 300) * n ≤ c * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn0.le
      _ = n / (162 ^ 2 * (4 * 12800 ^ 2 * exp 30 + 42496)) := by simp only [c]; ring
      _ ≤ #{K ∈ Icc 1 n | 0 < G K} := h1
      _ ≤ _ := by exact_mod_cast hsub
  · have h1 : 1 ≤ #{a ∈ Ioc 0 n | a ∈ goldSet} :=
      card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, Or.inr (Or.inl rfl)⟩⟩
    have hn3 : (n : ℝ) ≤ 300 := by exact_mod_cast (by omega : n ≤ 300)
    calc min c (1 / 300) * n ≤ 1 / 300 * n := mul_le_mul_of_nonneg_right (min_le_right _ _) hn0.le
      _ ≤ 1 := by linarith
      _ ≤ _ := by exact_mod_cast h1

/-- `n` is a sum of at most `c` terms, each `1` or a prime. -/
def Good (n c : ℕ) : Prop := ∃ l : List ℕ, (∀ x ∈ l, x = 1 ∨ x.Prime) ∧ l.length ≤ c ∧ l.sum = n

lemma good_of_mem {n : ℕ} (h : n ∈ goldSet) : Good n 2 := by
  rcases h with rfl | rfl | h
  · exact ⟨[], by simp, by simp, rfl⟩
  · exact ⟨[1], by simp, by simp, rfl⟩
  · rw [G_eq] at h
    obtain ⟨p, hp⟩ := card_pos.mp h
    rw [mem_filter, mem_range] at hp
    refine ⟨[p, n - p], ?_, by simp, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inr hp.2.1
      · exact Or.inr hp.2.2
    · simp only [List.sum_cons, List.sum_nil, add_zero]; omega

lemma good_nsmul : ∀ (k n : ℕ), n ∈ k • goldSet → Good n (2 * k)
  | 0, n, h => by
    rw [zero_nsmul, Set.mem_zero] at h
    exact ⟨[], by simp, by simp, h.symm⟩
  | k + 1, n, h => by
    rw [succ_nsmul] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp h
    obtain ⟨l1, h1, hl1, hs1⟩ := good_nsmul k x hx
    obtain ⟨l2, h2, hl2, hs2⟩ := good_of_mem hy
    refine ⟨l1 ++ l2, fun z hz => ?_, by simp; omega, by simp [hs1, hs2]⟩
    rcases List.mem_append.mp hz with hz | hz
    · exact h1 z hz
    · exact h2 z hz

/-- Every `m ≥ 2` is a sum of at most `m` primes (twos and threes). -/
lemma primes_of_ge_two : ∀ m : ℕ, 2 ≤ m →
    ∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.length ≤ m ∧ l.sum = m
  | 0, h | 1, h => absurd h (by norm_num)
  | 2, _ => ⟨[2], by simp [Nat.prime_two], by simp, rfl⟩
  | 3, _ => ⟨[3], by simp [Nat.prime_three], by simp, rfl⟩
  | m + 4, _ => by
    obtain ⟨l, h1, h2, h3⟩ := primes_of_ge_two (m + 2) (by omega)
    refine ⟨2 :: l, fun p hp => ?_, by simp; omega, by simp [h3]; omega⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Nat.prime_two
    · exact h1 p hp

/-- Absorb the ones of a `Good` decomposition into a final sum of twos and threes. -/
lemma absorb : ∀ (l : List ℕ), (∀ x ∈ l, x = 1 ∨ x.Prime) → ∀ m : ℕ, 2 ≤ m →
    ∃ l' : List ℕ, (∀ p ∈ l', p.Prime) ∧ l'.length ≤ l.length + m ∧ l'.sum = l.sum + m
  | [], _, m, hm => by
    obtain ⟨l', h1, h2, h3⟩ := primes_of_ge_two m hm
    exact ⟨l', h1, by simpa using h2, by simpa using h3⟩
  | x :: l, h, m, hm => by
    have hl : ∀ y ∈ l, y = 1 ∨ y.Prime := fun y hy => h y (List.mem_cons_of_mem x hy)
    rcases h x List.mem_cons_self with rfl | hx
    · obtain ⟨l', h1, h2, h3⟩ := absorb l hl (m + 1) (by omega)
      exact ⟨l', h1, by simp; omega, by simp; omega⟩
    · obtain ⟨l', h1, h2, h3⟩ := absorb l hl m hm
      refine ⟨x :: l', fun p hp => ?_, by simp; omega, by simp [h3]; omega⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hx
      · exact h1 p hp

/-- **Schnirelmann's theorem** (1930): there is a constant `C` such that every integer `n ≥ 2` is
a sum of at most `C` primes. -/
theorem schnirelmann_goldbach :
    ∃ C : ℕ, ∀ n, 2 ≤ n → ∃ l : List ℕ, (∀ p ∈ l, p.Prime) ∧ l.length ≤ C ∧ l.sum = n := by
  classical
  obtain ⟨k, hk⟩ := SchnirelmannThm.exists_nsmul_eq_univ (A := goldSet) (Or.inl rfl) density_pos
  refine ⟨2 * k + 2, fun n hn => ?_⟩
  have hmem : n - 2 ∈ k • goldSet := by rw [hk]; trivial
  obtain ⟨l, h1, h2, h3⟩ := good_nsmul k _ hmem
  obtain ⟨l', h1', h2', h3'⟩ := absorb l h1 2 le_rfl
  exact ⟨l', h1', by omega, by omega⟩

end SchnirelmannGoldbach
