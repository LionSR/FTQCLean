/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The divisor bound and divisor sums over intervals

* `Nat.card_divisors_pow_le`: the divisor bound `τ(n)^K ≤ (K! 2^K)^{2^K} n`, from
  `τ(n) = ∏_{p^a ∥ n} (a + 1)` and `(a + 1)^K ≤ K! 2^K 2^a`;
* `Nat.sum_Icc_sum_divisors_le`: `∑_{n ≤ Y} ∑_{d e = n} f(d) f(e) ≤ (∑_{d ≤ Y} f(d))²` for
  `f ≥ 0`, so `∑_{n ≤ Y} τ(n)/n ≤ (1 + log Y)²` (`Nat.sum_Icc_card_divisors_div_le`) and
  `∑_{n ≤ Y odd} τ(n)/n² ≤ 25/16` (`Nat.sum_Icc_odd_card_divisors_div_sq_le`);
* `Nat.sum_Icc_sum_sq_dvd_div_le`: `∑_{n ≤ X} n⁻¹ ∑_{e² ∣ n} e ≤ (1 + log X)²`.

These are the divisor-sum estimates of the circle method for the norm equation in the proof of
Gottesman, Theorem 15.2 (i); see `docs/paper-gaps/thm15_2_clause_i.tex`.
-/

namespace Nat

open Finset

/-- `(a + 1)^K ≤ K! 2^K 2^a`, from `(a + 1)^K ≤ (a + K)! / a! = K! C(a + K, K)`. -/
theorem succ_pow_le_mul_two_pow (a K : ℕ) : (a + 1) ^ K ≤ K ! * 2 ^ K * 2 ^ a := by
  have h1 : (a + 1) ^ K ≤ (a + K).descFactorial K := by
    have := pow_sub_le_descFactorial (a + K) K
    rwa [show a + K + 1 - K = a + 1 by omega] at this
  rw [descFactorial_eq_factorial_mul_choose] at h1
  calc (a + 1) ^ K ≤ K ! * (a + K).choose K := h1
    _ ≤ K ! * 2 ^ (a + K) := Nat.mul_le_mul_left _ (choose_le_two_pow _ _)
    _ = K ! * 2 ^ K * 2 ^ a := by rw [pow_add]; ring

/-- **The divisor bound** `τ(n)^K ≤ (K! 2^K)^{2^K} n`: each prime power `p^a ∥ n` contributes
`(a + 1)^K ≤ p^a` if `p ≥ 2^K`, and `(a + 1)^K ≤ K! 2^K p^a` otherwise. -/
theorem card_divisors_pow_le (K : ℕ) {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card ^ K ≤ (K ! * 2 ^ K) ^ (2 ^ K) * n := by
  classical
  have hc1 : 1 ≤ K ! * 2 ^ K := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hp : ∀ p ∈ n.primeFactors, (n.factorization p + 1) ^ K ≤
      (if p < 2 ^ K then K ! * 2 ^ K else 1) * p ^ n.factorization p := by
    intro p hpP
    have hp2 : 2 ≤ p := (prime_of_mem_primeFactors hpP).two_le
    by_cases hpK : p < 2 ^ K
    · simp only [hpK, ↓reduceIte]
      calc (n.factorization p + 1) ^ K ≤ K ! * 2 ^ K * 2 ^ n.factorization p :=
            succ_pow_le_mul_two_pow _ _
        _ ≤ K ! * 2 ^ K * p ^ n.factorization p :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp2 _)
    · simp only [hpK, ↓reduceIte, one_mul]
      have ha : n.factorization p + 1 ≤ 2 ^ n.factorization p := Nat.lt_two_pow_self
      calc (n.factorization p + 1) ^ K ≤ (2 ^ n.factorization p) ^ K := Nat.pow_le_pow_left ha _
        _ = (2 ^ K) ^ n.factorization p := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_left (by omega) _
  have hcard : #((n.primeFactors).filter fun p => p < 2 ^ K) ≤ 2 ^ K := by
    calc #((n.primeFactors).filter fun p => p < 2 ^ K) ≤ #(range (2 ^ K)) :=
          card_le_card fun p hp => mem_range.2 (mem_filter.1 hp).2
      _ = 2 ^ K := card_range _
  calc n.divisors.card ^ K = ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ K := by
        rw [card_divisors hn, prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors,
          (if p < 2 ^ K then K ! * 2 ^ K else 1) * p ^ n.factorization p := prod_le_prod hp
    _ = (K ! * 2 ^ K) ^ #((n.primeFactors).filter fun p => p < 2 ^ K) * n := by
        rw [prod_mul_distrib, ← prod_primeFactors_pow_factorization hn, prod_ite, prod_const,
          prod_const_one, mul_one]
    _ ≤ (K ! * 2 ^ K) ^ (2 ^ K) * n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc1 hcard)

/-- `∑_{1 ≤ n ≤ Y} 1/n ≤ 1 + log Y`. -/
theorem sum_Icc_inv_le (Y : ℕ) : ∑ d ∈ Icc 1 Y, 1 / (d : ℝ) ≤ 1 + Real.log Y := by
  have h := harmonic_le_one_add_log Y
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa only [one_div] using h

theorem sum_Icc_inv_nonneg (Y : ℕ) : 0 ≤ ∑ d ∈ Icc 1 Y, 1 / (d : ℝ) :=
  sum_nonneg fun _ _ => by positivity

/-- `∑_{n ≤ Y} ∑_{d e = n} f(d) f(e) ≤ (∑_{d ≤ Y} f(d))²` for nonnegative `f`. -/
theorem sum_Icc_sum_divisors_le {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (Y : ℕ) :
    ∑ n ∈ Icc 1 Y, ∑ d ∈ n.divisors, f d * f (n / d) ≤ (∑ d ∈ Icc 1 Y, f d) ^ 2 := by
  have h1 : ∀ n, ∑ d ∈ n.divisors, f d * f (n / d) =
      ∑ x ∈ n.divisorsAntidiagonal, f x.1 * f x.2 :=
    fun n => (Nat.sum_divisorsAntidiagonal (fun a b => f a * f b)).symm
  simp_rw [h1]
  rw [← sum_biUnion]
  · rw [sq, sum_mul_sum, ← sum_product']
    refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => mul_nonneg (hf _) (hf _)
    intro p hp
    obtain ⟨n, hn, hpn⟩ := mem_biUnion.1 hp
    rw [mem_divisorsAntidiagonal] at hpn
    rw [mem_Icc] at hn
    have ha : p.1 ≠ 0 := fun h => by rw [h, zero_mul] at hpn; omega
    have hb : p.2 ≠ 0 := fun h => by rw [h, mul_zero] at hpn; omega
    have ha' : p.1 ≤ n := hpn.1 ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb)
    have hb' : p.2 ≤ n := hpn.1 ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha)
    rw [mem_product, mem_Icc, mem_Icc]
    omega
  · intro m _ n _ hmn
    refine disjoint_left.2 fun p hm hn => hmn ?_
    rw [mem_divisorsAntidiagonal] at hm hn
    rw [← hm.1, hn.1]

/-- `∑_{n ≤ Y} τ(n)/n ≤ (1 + log Y)²`. -/
theorem sum_Icc_card_divisors_div_le (Y : ℕ) :
    ∑ n ∈ Icc 1 Y, (n.divisors.card : ℝ) / n ≤ (1 + Real.log Y) ^ 2 := by
  have h : ∀ n ∈ Icc 1 Y, (n.divisors.card : ℝ) / n =
      ∑ d ∈ n.divisors, 1 / (d : ℝ) * (1 / ((n / d : ℕ) : ℝ)) := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have : 1 ≤ n := (mem_Icc.1 hn).1
      positivity
    rw [card_eq_sum_ones, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun d hd => ?_
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd0]
    field_simp
    simp
  rw [sum_congr rfl h]
  refine (sum_Icc_sum_divisors_le (f := fun d => 1 / (d : ℝ)) (fun n => by positivity) Y).trans ?_
  exact pow_le_pow_left₀ (sum_Icc_inv_nonneg Y) (sum_Icc_inv_le Y) 2

/-- `∑_{d ≤ 2J + 1 odd} 1/d² ≤ 5/4 - 1/(4(J + 1))`, by `1/d² ≤ 1/((d - 1)(d + 1))`. -/
theorem sum_Icc_odd_inv_sq_le_aux (J : ℕ) :
    ∑ d ∈ Icc 1 (2 * J + 1), (if d % 2 = 1 then 1 / (d : ℝ) ^ 2 else 0) ≤
      5 / 4 - 1 / (4 * ((J : ℝ) + 1)) := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [show 2 * (J + 1) + 1 = 2 * J + 2 + 1 by ring, sum_Icc_succ_top (by omega),
      sum_Icc_succ_top (by omega)]
    have h1 : (2 * J + 1 + 1) % 2 = 0 := by omega
    have h2 : (2 * J + 2 + 1) % 2 = 1 := by omega
    rw [ite_eq_right (by omega : ¬ (2 * J + 1 + 1) % 2 = 1), ite_eq_left h2, add_zero]
    have key : 1 / ((2 * J + 2 + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (4 * ((J : ℝ) + 1)) -
        1 / (4 * ((J : ℝ) + 2)) := by
      have e : 1 / (4 * ((J : ℝ) + 1)) - 1 / (4 * ((J : ℝ) + 2)) =
          1 / (4 * ((J : ℝ) + 1) * ((J : ℝ) + 2)) := by
        field_simp
        ring
      rw [e]
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast
      nlinarith
    have e2 : (((J + 1 : ℕ) : ℝ) + 1) = (J : ℝ) + 2 := by push_cast; ring
    rw [e2]
    linarith

/-- `∑_{d ≤ Y odd} 1/d² ≤ 5/4`. -/
theorem sum_Icc_odd_inv_sq_le (Y : ℕ) :
    ∑ d ∈ Icc 1 Y, (if d % 2 = 1 then 1 / (d : ℝ) ^ 2 else 0) ≤ 5 / 4 := by
  have hsub : Icc 1 Y ⊆ Icc 1 (2 * (Y / 2) + 1) := Icc_subset_Icc le_rfl (by omega)
  refine (sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => ?_).trans
    ((sum_Icc_odd_inv_sq_le_aux _).trans ?_)
  · split_ifs <;> positivity
  · have : 0 ≤ 1 / (4 * ((Y / 2 : ℕ) + 1 : ℝ)) := by positivity
    linarith

/-- `∑_{n ≤ Y odd} τ(n)/n² ≤ 25/16`. -/
theorem sum_Icc_odd_card_divisors_div_sq_le (Y : ℕ) :
    ∑ n ∈ Icc 1 Y, (if n % 2 = 1 then (n.divisors.card : ℝ) / (n : ℝ) ^ 2 else 0) ≤ 25 / 16 := by
  set f : ℕ → ℝ := fun d => if d % 2 = 1 then 1 / (d : ℝ) ^ 2 else 0 with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by simp only [hf]; split_ifs <;> positivity
  have h : ∀ n ∈ Icc 1 Y, (if n % 2 = 1 then (n.divisors.card : ℝ) / (n : ℝ) ^ 2 else 0) =
      ∑ d ∈ n.divisors, f d * f (n / d) := by
    intro n hn
    have hn0 : n ≠ 0 := by rw [mem_Icc] at hn; omega
    by_cases hodd : n % 2 = 1
    · rw [ite_eq_left hodd, card_eq_sum_ones, Nat.cast_sum, sum_div]
      refine sum_congr rfl fun d hd => ?_
      have hdn := Nat.dvd_of_mem_divisors hd
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      have hdodd : d % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one d with h | h
        · exact absurd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) hdn) (by omega)
        · exact h
      have hqodd : n / d % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one (n / d) with h | h
        · exact absurd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h) (Nat.div_dvd_of_dvd hdn))
            (by omega)
        · exact h
      simp only [hf, hdodd, hqodd, ↓reduceIte]
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
      rw [Nat.cast_div hdn hd']
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
      field_simp
      simp
    · rw [ite_eq_right hodd]
      refine (sum_eq_zero fun d hd => ?_).symm
      have hdn := Nat.dvd_of_mem_divisors hd
      have hprod : d * (n / d) = n := Nat.mul_div_cancel' hdn
      simp only [hf]
      by_cases hd2 : d % 2 = 1
      · have hq2 : n / d % 2 ≠ 1 := by
          intro hq
          have : n % 2 = 1 := by rw [← hprod, Nat.mul_mod, hd2, hq]
          exact hodd this
        rw [ite_eq_right hq2, mul_zero]
      · rw [ite_eq_right hd2, zero_mul]
  rw [sum_congr rfl h]
  refine (sum_Icc_sum_divisors_le hf0 Y).trans ?_
  have h54 := sum_Icc_odd_inv_sq_le Y
  have h0 : 0 ≤ ∑ d ∈ Icc 1 Y, f d := sum_nonneg fun d _ => hf0 d
  calc (∑ d ∈ Icc 1 Y, f d) ^ 2 ≤ (5 / 4) ^ 2 := pow_le_pow_left₀ h0 h54 2
    _ = 25 / 16 := by norm_num

/-- `∑_{n ≤ X} n⁻¹ ∑_{e² ∣ n} e ≤ (1 + log X)²`: the multiples of `e²` up to `X` are `e² g`
with `g ≤ X/e²`, so the sum is at most `∑_{e ≤ X} e⁻¹ ∑_{g ≤ X} g⁻¹`. -/
theorem sum_Icc_sum_sq_dvd_div_le (X : ℕ) :
    ∑ n ∈ Icc 1 X, (∑ e ∈ n.divisors with e * e ∣ n, (e : ℝ)) / n ≤ (1 + Real.log X) ^ 2 := by
  have hswap : ∑ n ∈ Icc 1 X, (∑ e ∈ n.divisors with e * e ∣ n, (e : ℝ)) / n =
      ∑ e ∈ Icc 1 X, ∑ n ∈ Icc 1 X with e * e ∣ n, (e : ℝ) / n := by
    simp_rw [sum_div]
    refine sum_comm' fun n e => ?_
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
      have he : 1 ≤ e := Nat.pos_of_ne_zero fun h => by rw [h] at h3; exact h4 (zero_dvd_iff.1 h3)
      exact ⟨⟨⟨h1, h2⟩, h5⟩, he, (Nat.le_of_dvd (by omega) h3).trans h2⟩
    · rintro ⟨⟨⟨h1, h2⟩, h5⟩, h3, h4⟩
      exact ⟨⟨h1, h2⟩, ⟨Nat.dvd_trans (Nat.dvd_mul_right e e) h5, by omega⟩, h5⟩
  rw [hswap]
  set H := ∑ g ∈ Icc 1 X, 1 / (g : ℝ) with hH
  have hH0 : 0 ≤ H := sum_Icc_inv_nonneg X
  have hinner : ∀ e ∈ Icc 1 X, ∑ n ∈ Icc 1 X with e * e ∣ n, (e : ℝ) / n ≤ 1 / (e : ℝ) * H := by
    intro e he
    have he1 : 1 ≤ e := (mem_Icc.1 he).1
    have hee : 0 < e * e := Nat.mul_pos he1 he1
    have himage : (Icc 1 X).filter (fun n => e * e ∣ n) =
        (Icc 1 (X / (e * e))).image fun g => e * e * g := by
      ext n
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨g, rfl⟩⟩
        refine ⟨g, ⟨Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at h1; omega, ?_⟩, rfl⟩
        rw [Nat.le_div_iff_mul_le hee, mul_comm]
        exact h2
      · rintro ⟨g, ⟨h1, h2⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hee h1, ?_⟩, Nat.dvd_mul_right _ _⟩
        rw [Nat.le_div_iff_mul_le hee, mul_comm] at h2
        exact h2
    rw [himage, sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hee h]
    have he' : (0 : ℝ) < e := by exact_mod_cast he1
    calc ∑ g ∈ Icc 1 (X / (e * e)), (e : ℝ) / ((e * e * g : ℕ) : ℝ)
        = 1 / (e : ℝ) * ∑ g ∈ Icc 1 (X / (e * e)), 1 / (g : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl fun g _ => ?_
          push_cast
          field_simp
      _ ≤ 1 / (e : ℝ) * H := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
            (Icc_subset_Icc le_rfl (Nat.div_le_self _ _)) fun _ _ _ => by positivity)
            (by positivity)
  calc ∑ e ∈ Icc 1 X, ∑ n ∈ Icc 1 X with e * e ∣ n, (e : ℝ) / n
      ≤ ∑ e ∈ Icc 1 X, 1 / (e : ℝ) * H := sum_le_sum hinner
    _ = H ^ 2 := by rw [← sum_mul, sq]
    _ ≤ (1 + Real.log X) ^ 2 := pow_le_pow_left₀ hH0 (sum_Icc_inv_le X) 2

end Nat
