/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.BrunTitchmarshAP
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Titchmarsh's divisor problem: `∑_{p ≤ X} τ(p − 1) ≪ X`

We prove the upper bound in Titchmarsh's divisor problem
(`TitchmarshDivisor.sum_card_divisors_sub_one_le`):
`∑_{p ≤ X} τ(p − 1) ≤ (18 + 80 e⁴) X` for `X ≥ 3`.

## Proof

* **Divisor pairing** (`card_divisors_le`): `τ(n) ≤ 2 #{d ≤ √n : d ∣ n}`, via `d ↦ n / d`.
* **Double counting** (`sum_card_divisors_le`): the sum is at most
  `2 ∑_{d ≤ √X} π(X; d, 1)`.
* **Brun–Titchmarsh** (`BrunTitchmarshAP.card_primes_le` with `D = X^{1/10}`):
  `π(X; d, 1) ≤ 20 X / (φ(d) log X) + 9 X^{2/5}`.
* **Reciprocal totients** (`sum_inv_totient_le`): `∑_{d ≤ Y} 1/φ(d) ≤ e⁴ (1 + log Y)`,
  from `1/φ(d) ≤ (1/d) ∏_{p ∣ d} (1 + 2/p)` (`inv_totient_le`) expanded over squarefree
  divisors.
-/

open Finset Real

namespace TitchmarshDivisor

lemma totient_real (n : ℕ) :
    (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  simpa using this

lemma inv_totient_le (n : ℕ) (hn : 0 < n) :
    1 / (n.totient : ℝ) ≤ 1 / n * ∏ p ∈ n.primeFactors, (1 + 2 / (p : ℝ)) := by
  have hpos : ∀ p ∈ n.primeFactors, 0 < 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
    linarith
  have hP : 0 < ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := prod_pos hpos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 1 ≤ ∏ p ∈ n.primeFactors, ((1 - (p : ℝ)⁻¹) * (1 + 2 / (p : ℝ))) := by
    refine one_le_prod₀ fun p hp => ?_
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    rw [inv_eq_one_div, ← sub_nonneg]
    have : (1 - 1 / (p : ℝ)) * (1 + 2 / p) - 1 = (p - 2) / p ^ 2 := by field_simp; ring
    rw [this]; exact div_nonneg (by linarith) (by positivity)
  rw [prod_mul_distrib] at h1
  rw [totient_real, div_le_iff₀ (by positivity)]
  calc (1 : ℝ) ≤ (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) *
        ∏ p ∈ n.primeFactors, (1 + 2 / (p : ℝ)) := h1
    _ = _ := by field_simp

lemma sum_dvd_inv_le (X m : ℕ) (hm : 0 < m) :
    ∑ d ∈ Icc 1 X with m ∣ d, 1 / (d : ℝ) ≤ 1 / m * (1 + log X) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hsub : (Icc 1 X).filter (m ∣ ·) ⊆ (Icc 1 X).image (m * ·) := by
    intro d hd
    simp only [mem_filter, mem_Icc] at hd
    obtain ⟨k, rfl⟩ := hd.2
    refine mem_image.mpr ⟨k, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | h <;> omega
    · exact le_trans (Nat.le_mul_of_pos_left k hm) hd.1.2
  calc ∑ d ∈ Icc 1 X with m ∣ d, 1 / (d : ℝ)
      ≤ ∑ d ∈ (Icc 1 X).image (m * ·), 1 / (d : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ k ∈ Icc 1 X, 1 / ((m * k : ℕ) : ℝ) :=
        sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hm h
    _ = 1 / m * ∑ k ∈ Icc 1 X, (k : ℝ)⁻¹ := by
        rw [mul_sum]; refine sum_congr rfl fun k _ => ?_; push_cast; field_simp
    _ ≤ 1 / m * (1 + log X) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := harmonic_le_one_add_log X
        simpa [harmonic_eq_sum_Icc] using this

/-- `∑_{d ≤ X} 1/φ(d) ≤ e⁴ (1 + log X)`. -/
theorem sum_inv_totient_le (X : ℕ) :
    ∑ d ∈ Icc 1 X, 1 / (d.totient : ℝ) ≤ exp 4 * (1 + log X) := by
  classical
  set Q := {p ∈ range (X + 1) | p.Prime}
  set f : Finset ℕ → ℝ := fun T => ∏ p ∈ T, (2 / (p : ℝ))
  have hf0 : ∀ T, 0 ≤ f T := fun T => prod_nonneg fun _ _ => by positivity
  have hL : 0 ≤ 1 + log (X : ℝ) := by
    have := Real.log_natCast_nonneg X; linarith
  have step : ∀ d ∈ Icc 1 X, 1 / (d.totient : ℝ) ≤
      ∑ T ∈ Q.powerset, if (∏ p ∈ T, p) ∣ d then f T * (1 / d) else 0 := by
    intro d hd
    rw [mem_Icc] at hd
    refine (inv_totient_le d (by omega)).trans ?_
    rw [prod_one_add, mul_sum]
    calc ∑ T ∈ d.primeFactors.powerset, 1 / (d : ℝ) * ∏ p ∈ T, (2 / (p : ℝ))
        = ∑ T ∈ d.primeFactors.powerset,
            if (∏ p ∈ T, p) ∣ d then f T * (1 / d) else 0 := by
          refine sum_congr rfl fun T hT => ?_
          rw [mem_powerset] at hT
          rw [ite_eq_left_of_eq_true _ _ (eq_true ?_), mul_comm]
          exact (prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors
            (hT hp)).prime) fun p hp => Nat.dvd_of_mem_primeFactors (hT hp))
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T _ _ => by
            split_ifs
            · exact mul_nonneg (hf0 T) (by positivity)
            · exact le_rfl
          rw [mem_powerset] at hT ⊢
          intro p hp
          have := hT hp
          simp only [Q, mem_filter, mem_range]
          refine ⟨?_, Nat.prime_of_mem_primeFactors this⟩
          have := Nat.le_of_mem_primeFactors this
          omega
  calc ∑ d ∈ Icc 1 X, 1 / (d.totient : ℝ)
      ≤ ∑ d ∈ Icc 1 X, ∑ T ∈ Q.powerset,
          if (∏ p ∈ T, p) ∣ d then f T * (1 / d) else 0 := sum_le_sum step
    _ = ∑ T ∈ Q.powerset, f T * ∑ d ∈ Icc 1 X with (∏ p ∈ T, p) ∣ d, 1 / (d : ℝ) := by
        rw [sum_comm]
        refine sum_congr rfl fun T _ => ?_
        rw [mul_sum, sum_filter]
    _ ≤ ∑ T ∈ Q.powerset, f T * (1 / ((∏ p ∈ T, p : ℕ) : ℝ) * (1 + log X)) := by
        refine sum_le_sum fun T hT => mul_le_mul_of_nonneg_left ?_ (hf0 T)
        refine sum_dvd_inv_le X _ (prod_pos fun p hp => ?_)
        rw [mem_powerset] at hT
        have := hT hp
        simp only [Q, mem_filter] at this
        exact this.2.pos
    _ = (1 + log X) * ∑ T ∈ Q.powerset, ∏ p ∈ T, (2 / (p : ℝ) ^ 2) := by
        rw [mul_sum]
        refine sum_congr rfl fun T _ => ?_
        simp only [f]
        push_cast
        rw [← mul_assoc, mul_comm _ (1 + log (X : ℝ)), mul_one_div, ← prod_div_distrib]
        congr 1
        refine prod_congr rfl fun p _ => ?_
        ring
    _ = (1 + log X) * ∏ p ∈ Q, (1 + 2 / (p : ℝ) ^ 2) := by rw [prod_one_add]
    _ ≤ (1 + log X) * exp (∑ p ∈ Q, 2 / (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (prod_one_add_le_exp_sum _ fun _ => by positivity) hL
    _ ≤ (1 + log X) * exp 4 := by
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hL
        have hsub : Q ⊆ Icc 1 X := by
          intro p hp
          simp only [Q, mem_filter, mem_range] at hp
          rw [mem_Icc]; exact ⟨hp.2.one_lt.le, by omega⟩
        calc ∑ p ∈ Q, 2 / (p : ℝ) ^ 2 = 2 * ∑ p ∈ Q, 1 / (p : ℝ) ^ 2 := by
              rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
          _ ≤ 2 * ∑ p ∈ Icc 1 X, 1 / (p : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub
                fun _ _ _ => by positivity) (by norm_num)
          _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (BrunTitchmarsh.sum_inv_sq_le _) (by norm_num)
          _ = 4 := by norm_num
    _ = exp 4 * (1 + log X) := by ring


/-- Divisor pairing `d ↔ n / d`: `τ(n) ≤ 2 #{d ≤ √n : d ∣ n}`. -/
lemma card_divisors_le (n : ℕ) :
    #n.divisors ≤ 2 * #{d ∈ Icc 1 (Nat.sqrt n) | d ∣ n} := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hA : #{d ∈ n.divisors | d * d ≤ n} ≤ #{d ∈ Icc 1 (Nat.sqrt n) | d ∣ n} := by
    refine card_le_card fun d hd => ?_
    simp only [mem_filter, Nat.mem_divisors, mem_Icc] at hd ⊢
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd.1.1 hn, Nat.le_sqrt.mpr hd.2⟩, hd.1.1⟩
  have hB : #{d ∈ n.divisors | ¬ d * d ≤ n} ≤ #{d ∈ n.divisors | d * d ≤ n} := by
    refine card_le_card_of_injOn (fun d => n / d) (fun d hd => ?_) fun a ha b hb h => ?_
    · simp only [coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨⟨e, he⟩, hn0⟩, hdd⟩ := hd
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
      rw [he, Nat.mul_div_cancel_left _ hd0]
      refine ⟨⟨Dvd.intro_left _ rfl, by rw [← he]; exact hn0⟩, ?_⟩
      rw [he] at hdd
      have : e < d := by
        by_contra h; push Not at h; exact hdd (Nat.mul_le_mul_left d h)
      exact Nat.mul_le_mul_right e this.le
    · simp only [coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at ha hb
      simp only at h
      rw [← Nat.div_div_self ha.1.1 ha.1.2, h, Nat.div_div_self hb.1.1 hb.1.2]
  have := card_filter_add_card_filter_not (s := n.divisors) (fun d => d * d ≤ n)
  omega

/-- The divisor-sum over shifted primes is bounded by a sum over progressions. -/
lemma sum_card_divisors_le (X : ℕ) :
    ∑ p ∈ range (X + 1) with p.Prime, #(p - 1).divisors ≤
      2 * ∑ d ∈ Icc 1 (Nat.sqrt X), #{p ∈ Ioc 0 (0 + X) | p.Prime ∧ p ≡ 1 [MOD d]} := by
  classical
  calc ∑ p ∈ range (X + 1) with p.Prime, #(p - 1).divisors
      ≤ ∑ p ∈ range (X + 1) with p.Prime, 2 * #{d ∈ Icc 1 (Nat.sqrt X) | d ∣ p - 1} := by
        refine sum_le_sum fun p hp => (card_divisors_le _).trans ?_
        refine Nat.mul_le_mul_left 2 (card_le_card fun d hd => ?_)
        simp only [mem_filter, mem_Icc] at hd ⊢
        refine ⟨⟨hd.1.1, hd.1.2.trans (Nat.sqrt_le_sqrt ?_)⟩, hd.2⟩
        simp only [mem_filter, mem_range] at hp; omega
    _ = 2 * ∑ d ∈ Icc 1 (Nat.sqrt X), #{p ∈ range (X + 1) | p.Prime ∧ d ∣ p - 1} := by
        rw [← mul_sum]
        congr 1
        have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := (range (X + 1)).filter Nat.Prime) (t := Icc 1 (Nat.sqrt X))
          (r := fun p d => d ∣ p - 1)
        simp only [bipartiteAbove, bipartiteBelow, filter_filter] at this
        exact this
    _ ≤ _ := by
        refine Nat.mul_le_mul_left 2 (sum_le_sum fun d _ => card_le_card fun p hp => ?_)
        simp only [mem_filter, mem_range, mem_Ioc] at hp ⊢
        have h1 : 1 ≤ p := hp.2.1.one_lt.le
        exact ⟨⟨by omega, by omega⟩, hp.2.1, ((Nat.modEq_iff_dvd' h1).mpr hp.2.2).symm⟩


/-- **Titchmarsh's divisor problem (upper bound)**: `∑_{p ≤ X} τ(p − 1) ≤ (18 + 80 e⁴) X`
for `X ≥ 3`. -/
theorem sum_card_divisors_sub_one_le (X : ℕ) (hX : 3 ≤ X) :
    (∑ p ∈ range (X + 1) with p.Prime, #(p - 1).divisors : ℝ) ≤ (18 + 80 * exp 4) * X := by
  have hXr : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hlog : 1 ≤ log (X : ℝ) := by
    rw [le_log_iff_exp_le hX0]; have := Real.exp_one_lt_d9; linarith
  set D := (X : ℝ) ^ ((1 : ℝ) / 10)
  have hD : 1 < D := Real.one_lt_rpow (by linarith) (by norm_num)
  have hlogD : log D = log X / 10 := by rw [Real.log_rpow hX0]; ring
  have hD4 : D ^ 4 = (X : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  have hDle : D ≤ (X : ℝ) ^ ((2 : ℝ) / 5) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  set Y := Nat.sqrt X
  have hY : (Y : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 5) ≤ X := by
    have h1 : (Y : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.nat_sqrt_le_real_sqrt
    calc (Y : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 5)
        ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((2 : ℝ) / 5) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (X : ℝ) ^ ((9 : ℝ) / 10) := by rw [← Real.rpow_add hX0]; norm_num
      _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = X := Real.rpow_one _
  have hlogY : log (Y : ℝ) ≤ log X := by
    rcases Nat.eq_zero_or_pos Y with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; linarith
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.sqrt_le_self X)
  have hbt : ∀ d ∈ Icc 1 Y, (#{p ∈ Ioc 0 (0 + X) | p.Prime ∧ p ≡ 1 [MOD d]} : ℝ) ≤
      9 * (X : ℝ) ^ ((2 : ℝ) / 5) + 20 * X / log X * (1 / (d.totient : ℝ)) := by
    intro d hd
    rw [mem_Icc] at hd
    have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    refine (BrunTitchmarshAP.card_primes_le 0 X d 1 (by omega) hD).trans ?_
    rw [hlogD, hD4]
    have : 2 * (X : ℝ) / (d.totient * (log X / 10)) = 20 * X / log X * (1 / d.totient) := by
      field_simp; ring
    rw [this]; linarith
  have key : (∑ p ∈ range (X + 1) with p.Prime, #(p - 1).divisors : ℝ) ≤
      2 * ∑ d ∈ Icc 1 Y, (#{p ∈ Ioc 0 (0 + X) | p.Prime ∧ p ≡ 1 [MOD d]} : ℝ) := by
    exact_mod_cast sum_card_divisors_le X
  calc (∑ p ∈ range (X + 1) with p.Prime, #(p - 1).divisors : ℝ)
      ≤ 2 * ∑ d ∈ Icc 1 Y, (#{p ∈ Ioc 0 (0 + X) | p.Prime ∧ p ≡ 1 [MOD d]} : ℝ) := key
    _ ≤ 2 * ∑ d ∈ Icc 1 Y,
          (9 * (X : ℝ) ^ ((2 : ℝ) / 5) + 20 * X / log X * (1 / (d.totient : ℝ))) := by
        gcongr with d hd; exact hbt d hd
    _ = 2 * (9 * (Y * (X : ℝ) ^ ((2 : ℝ) / 5)) +
          20 * X / log X * ∑ d ∈ Icc 1 Y, 1 / (d.totient : ℝ)) := by
        rw [sum_add_distrib, sum_const, ← mul_sum]; simp; ring
    _ ≤ 2 * (9 * X + 20 * X / log X * (exp 4 * (1 + log Y))) := by
        gcongr; exact sum_inv_totient_le Y
    _ ≤ 2 * (9 * X + 20 * X / log X * (exp 4 * (2 * log X))) := by gcongr; linarith
    _ = (18 + 80 * exp 4) * X := by field_simp; ring

end TitchmarshDivisor
