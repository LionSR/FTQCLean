/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.SelbergFundamental
import FTQCLean.ForMathlib.FiniteField.TotientAverage
import Mathlib.NumberTheory.Primorial

/-!
# A Brun–Titchmarsh inequality from the Selberg sieve

For every `D > 1`, the number of primes in an interval `(x, x + y]` satisfies

`π(x + y) - π(x) ≤ D + 2y / log D + 4D⁴`,

and with `D = y^{1/5}`, `π(x + y) - π(x) ≤ 10 y / log y + 5 y^{4/5}` for `y ≥ 2` — an upper bound
of the correct order `y / log y`, uniformly in `x`.

## Proof

Sift `(x, x + y]` (weights `1`, `X = y`, `ν(d) = 1/d`) by the primes `≤ z = ⌊D⌋`, i.e. by the
primorial `P = z#`. Primes above `z` survive, so
`π(x + y) - π(x) ≤ z + #{n ∈ (x, x + y] | (n, P) = 1}`. The fundamental theorem of the Selberg sieve
(`SelbergFundamental.siftedSum_le`) bounds the sifted set by `y / S(D) + ∑_{d ≤ D²} τ(d)² |R_d|`.

* `|R_d| ≤ 1`: an interval of length `y` contains `y/d + θ` multiples of `d`, `|θ| < 1`.
* `τ(d)² ≤ 4d` (divisors above `√d` pair with divisors below), so the error is `≤ 4D⁴`.
* `g(l) ≥ 1/l`, and every squarefree `l ≤ z` divides `P`, so
  `S(D) ≥ ∑_{l ≤ z squarefree} 1/l ≥ H_z / 2 ≥ (log D) / 2`, using `n = b² a` and `∑ 1/b² ≤ 2`.

The constant `10` is far from the optimal `2`; it reflects the crude bounds `g(l) ≥ 1/l` and
`τ(d)² ≤ 4d`.

## Main results

* `BrunTitchmarsh.card_divisors_le`: `τ(d) ≤ 2√d`.
* `BrunTitchmarsh.harmonic_le_two_sqfree`: `H_M ≤ 2 ∑_{k ≤ M squarefree} 1/k`.
* `BrunTitchmarsh.card_primes_le`, `BrunTitchmarsh.card_primes_le_rpow`.
-/

open Finset ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius

namespace BrunTitchmarsh

/-- `τ(d) ≤ 2 √d`: divisors above `√d` pair with divisors below. -/
lemma card_divisors_le (d : ℕ) : #(Nat.divisors d) ≤ 2 * Nat.sqrt d := by
  set s := Nat.sqrt d
  have hsplit := card_filter_add_card_filter_not (s := Nat.divisors d) (fun e => e ≤ s)
  have h1 : #{e ∈ Nat.divisors d | e ≤ s} ≤ s := by
    calc #{e ∈ Nat.divisors d | e ≤ s} ≤ #(Icc 1 s) := by
          refine card_le_card fun e he => ?_
          simp only [mem_filter, Nat.mem_divisors] at he
          rw [mem_Icc]
          exact ⟨Nat.pos_of_dvd_of_pos he.1.1 (Nat.pos_of_ne_zero he.1.2), he.2⟩
      _ = s := by simp
  have h2 : #{e ∈ Nat.divisors d | ¬ e ≤ s} ≤ #{e ∈ Nat.divisors d | e ≤ s} := by
    refine card_le_card_of_injOn (fun e => d / e) ?_ ?_
    · intro e he
      simp only [coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at he ⊢
      obtain ⟨⟨hed, hd0⟩, hes⟩ := he
      refine ⟨⟨Nat.div_dvd_of_dvd hed, hd0⟩, ?_⟩
      have hlt : d < e * e := by
        have := Nat.lt_succ_sqrt' d
        have h3 : s + 1 ≤ e := by omega
        nlinarith
      have hq : d / e * e = d := Nat.div_mul_cancel hed
      have hq2 : d / e < e := by
        by_contra hc; push Not at hc
        nlinarith
      rw [Nat.le_sqrt]
      nlinarith
    · intro e he e' he' h
      simp only [coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors] at he he'
      simp only at h
      have := Nat.div_div_self he.1.1 he.1.2
      rw [← this, h, Nat.div_div_self he'.1.1 he'.1.2]
  omega

lemma card_divisors_sq_le (d : ℕ) : (#(Nat.divisors d) : ℝ) ^ 2 ≤ 4 * d := by
  have h := card_divisors_le d
  have h2 : (#(Nat.divisors d) : ℝ) ≤ 2 * Nat.sqrt d := by exact_mod_cast h
  have h3 : ((Nat.sqrt d : ℕ) : ℝ) ^ 2 ≤ d := by exact_mod_cast Nat.sqrt_le' d
  have h0 : (0 : ℝ) ≤ #(Nat.divisors d) := Nat.cast_nonneg _
  nlinarith

/-- The number of multiples of `d` in `(x, x + y]` is within `1` of `y / d`. -/
lemma abs_card_dvd_sub_le (x y d : ℕ) (hd : 0 < d) :
    |(#{n ∈ Ioc x (x + y) | d ∣ n} : ℝ) - y / d| ≤ 1 := by
  have hsplit : #{n ∈ Ioc 0 (x + y) | d ∣ n} = #{n ∈ Ioc 0 x | d ∣ n} +
      #{n ∈ Ioc x (x + y) | d ∣ n} := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext n; simp only [mem_filter, mem_Ioc, mem_union]; omega
    · rw [disjoint_left]
      intro n h1 h2
      simp only [mem_filter, mem_Ioc] at h1 h2
      omega
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at hsplit
  have hc : (#{n ∈ Ioc x (x + y) | d ∣ n} : ℝ) = ((x + y) / d : ℕ) - (x / d : ℕ) := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast (by omega : #{n ∈ Ioc x (x + y) | d ∣ n} + x / d =
      (x + y) / d)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have a1 : (((x + y) / d : ℕ) : ℝ) ≤ ((x + y : ℕ) : ℝ) / d := Nat.cast_div_le
  have a2 : ((x + y : ℕ) : ℝ) / d - 1 < (((x + y) / d : ℕ) : ℝ) := by
    have hb : ((x + y : ℕ) : ℝ) < (((x + y) / d : ℕ) : ℝ) * d + d := by
      exact_mod_cast Nat.lt_div_mul_add hd
    rw [div_sub_one hd'.ne', div_lt_iff₀ hd']; linarith
  have b1 : ((x / d : ℕ) : ℝ) ≤ (x : ℝ) / d := Nat.cast_div_le
  have b2 : (x : ℝ) / d - 1 < ((x / d : ℕ) : ℝ) := by
    have hb : (x : ℝ) < ((x / d : ℕ) : ℝ) * d + d := by exact_mod_cast Nat.lt_div_mul_add hd
    rw [div_sub_one hd'.ne', div_lt_iff₀ hd']; linarith
  have e1 : ((x + y : ℕ) : ℝ) / d = (x : ℝ) / d + y / d := by push_cast; ring
  rw [hc, abs_le]
  constructor <;> linarith

/-- `∑_{b ≤ M} 1/b² ≤ 2`. -/
lemma sum_inv_sq_le (M : ℕ) : ∑ b ∈ Icc 1 M, (1 : ℝ) / (b : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have e : Icc 1 M = insert 1 (Ico (1 + 1) (1 + 1 + (M - 1))) := by
    ext b; simp only [mem_Icc, mem_insert, mem_Ico]; omega
  rw [e, sum_insert (by simp)]
  have h := TotientAverage.sum_inv_sq_Ico_le 1 (M - 1) le_rfl
  have : (0 : ℝ) ≤ 1 / ((1 + (M - 1) : ℕ) : ℝ) := by positivity
  simp only [Nat.cast_one, one_pow, div_one] at h ⊢
  linarith

/-- `H_M ≤ 2 ∑_{k ≤ M squarefree} 1/k`, from `n = b² a` with `a` squarefree. -/
lemma harmonic_le_two_sqfree (M : ℕ) :
    ∑ n ∈ Icc 1 M, (1 : ℝ) / n ≤ 2 * ∑ k ∈ Icc 1 M with Squarefree k, (1 : ℝ) / k := by
  classical
  set A := {k ∈ Icc 1 M | Squarefree k}
  have hsub : Icc 1 M ⊆ (A ×ˢ Icc 1 M).image fun x : ℕ × ℕ => (x.2 ^ 2 * x.1 : ℕ) := by
    intro n hn
    rw [mem_Icc] at hn
    obtain ⟨a, b, ha, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < n)
    rw [mem_image]
    refine ⟨(a, b), ?_, hab⟩
    simp only [A, mem_product, mem_filter, mem_Icc]
    have ha' : a ≤ n := by rw [← hab]; exact Nat.le_mul_of_pos_left a (by positivity)
    have hb' : b ≤ n := by
      rw [← hab]; nlinarith
    exact ⟨⟨⟨ha, by omega⟩, hsq⟩, hb, by omega⟩
  calc ∑ n ∈ Icc 1 M, (1 : ℝ) / n
      ≤ ∑ n ∈ (A ×ˢ Icc 1 M).image (fun x : ℕ × ℕ => (x.2 ^ 2 * x.1 : ℕ)), (1 : ℝ) / n :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ x ∈ A ×ˢ Icc 1 M, (1 : ℝ) / (((x.2 ^ 2 * x.1 : ℕ)) : ℝ) :=
        sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = (∑ k ∈ A, (1 : ℝ) / k) * ∑ b ∈ Icc 1 M, (1 : ℝ) / (b : ℝ) ^ 2 := by
        rw [sum_mul_sum, sum_product]
        refine sum_congr rfl fun k _ => sum_congr rfl fun b _ => ?_
        push_cast
        rw [div_mul_div_comm, one_mul, mul_comm]
    _ ≤ (∑ k ∈ A, (1 : ℝ) / k) * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_le M) (sum_nonneg fun _ _ => by positivity)
    _ = 2 * ∑ k ∈ A, (1 : ℝ) / k := mul_comm _ _

/-- The arithmetic function `n ↦ 1/n`. -/
noncomputable def invId : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ)⁻¹, by simp⟩

lemma invId_apply (n : ℕ) : invId n = (n : ℝ)⁻¹ := rfl

lemma invId_mult : invId.IsMultiplicative := by
  refine ⟨by simp [invId_apply], fun {m n} _ => ?_⟩
  simp only [invId_apply, Nat.cast_mul, mul_inv]

/-- The sieve problem: the interval `(x, x + y]` sifted by the primes `≤ z`. -/
noncomputable def intervalSieve (x y z : ℕ) : BoundingSieve where
  support := Ioc x (x + y)
  prodPrimes := primorial z
  prodPrimes_squarefree := squarefree_primorial z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := y
  nu := invId
  nu_mult := invId_mult
  nu_pos_of_prime := fun p hp _ => by
    rw [invId_apply]; exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp _ => by
    rw [invId_apply]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

lemma abs_rem_le (x y z d : ℕ) (hd : d ∣ (intervalSieve x y z).prodPrimes) :
    |(intervalSieve x y z).rem d| ≤ 1 := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (primorial_pos z)
  have h := abs_card_dvd_sub_le x y d hd0
  simp only [rem, multSum, intervalSieve, invId_apply]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [inv_mul_eq_div]
  exact h

/-- Every squarefree `l ≤ z` divides the primorial `z#`. -/
lemma dvd_primorial_of_squarefree {l z : ℕ} (hl : Squarefree l) (hlz : l ≤ z) :
    l ∣ primorial z := by
  rw [← Nat.prod_primeFactors_of_squarefree hl, primorial]
  refine prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  rw [mem_filter, mem_range]
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpl := Nat.le_of_mem_primeFactors hp
  exact ⟨by omega, hp'⟩

/-- `S(D) ≥ (1/2) log D` for the interval sieve with `z = ⌊D⌋`. -/
lemma Ssum_ge (x y : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    Real.log D / 2 ≤ SelbergFundamental.Ssum (intervalSieve x y ⌊D⌋₊) D := by
  set s := intervalSieve x y ⌊D⌋₊
  set M := ⌊D⌋₊
  have hM1 : 1 ≤ M := Nat.one_le_floor_iff _ |>.mpr hD
  -- `g(l) ≥ 1/l`
  have hg : ∀ l ∈ SelbergFundamental.T s D, (1 : ℝ) / l ≤ s.selbergTerms l := by
    intro l _
    rw [selbergTerms_apply]
    have hν : s.nu l = (l : ℝ)⁻¹ := invId_apply l
    rw [hν, one_div]
    refine le_mul_of_one_le_right (by positivity) ?_
    refine one_le_prod₀ fun p hp => ?_
    have hp' := Nat.prime_of_mem_primeFactors hp
    have h1 : s.nu p = (p : ℝ)⁻¹ := invId_apply p
    rw [h1]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    have hpos : 0 < 1 - (p : ℝ)⁻¹ := by
      rw [sub_pos]; exact inv_lt_one_of_one_lt₀ hp1
    rw [one_le_inv₀ hpos]
    have : 0 < (p : ℝ)⁻¹ := by positivity
    linarith
  have hsub : {k ∈ Icc 1 M | Squarefree k} ⊆ SelbergFundamental.T s D := by
    intro k hk
    rw [mem_filter, mem_Icc] at hk
    simp only [SelbergFundamental.T, mem_filter, Nat.mem_divisors]
    refine ⟨⟨dvd_primorial_of_squarefree hk.2 hk.1.2, (primorial_pos M).ne'⟩, ?_⟩
    exact (Nat.cast_le.mpr hk.1.2).trans (Nat.floor_le (by linarith))
  have hH := harmonic_le_two_sqfree M
  have hlog := log_add_one_le_harmonic M
  rw [harmonic_eq_sum_Icc] at hlog
  push_cast at hlog
  simp only [← one_div] at hlog
  have hDM : D < M + 1 := Nat.lt_floor_add_one D
  have hlogD : Real.log D ≤ Real.log (M + 1) :=
    Real.log_le_log (by linarith) hDM.le
  calc Real.log D / 2 ≤ (∑ n ∈ Icc 1 M, (1 : ℝ) / n) / 2 := by linarith
    _ ≤ ∑ k ∈ Icc 1 M with Squarefree k, (1 : ℝ) / k := by linarith
    _ ≤ ∑ k ∈ SelbergFundamental.T s D, (1 : ℝ) / k :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ SelbergFundamental.Ssum s D := sum_le_sum hg

lemma coprime_of_prime_gt {p z : ℕ} (hp : p.Prime) (hpz : z < p) : Nat.Coprime (primorial z) p := by
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => ?_)
  rw [primorial] at h
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
  rw [mem_filter, mem_range] at hq
  have := (Nat.prime_dvd_prime_iff_eq hp hq.2).mp hpq
  omega

/-- **Brun–Titchmarsh inequality** (Selberg sieve, explicit form): for every `D > 1`, the number
of primes in `(x, x + y]` is at most `D + 2y / log D + 4 D⁴`. -/
theorem card_primes_le (x y : ℕ) {D : ℝ} (hD : 1 < D) :
    (#{p ∈ Ioc x (x + y) | p.Prime} : ℝ) ≤ D + 2 * y / Real.log D + 4 * D ^ 4 := by
  set z := ⌊D⌋₊
  set s := intervalSieve x y z
  have hD0 : (0 : ℝ) ≤ D := by linarith
  -- split off the primes `≤ z`
  have hsplit := card_filter_add_card_filter_not (s := {p ∈ Ioc x (x + y) | p.Prime})
    (fun p => p ≤ z)
  have hsmall : #{p ∈ {p ∈ Ioc x (x + y) | p.Prime} | p ≤ z} ≤ z := by
    calc _ ≤ #(Icc 1 z) := by
          refine card_le_card fun p hp => ?_
          simp only [mem_filter, mem_Ioc] at hp
          rw [mem_Icc]; exact ⟨hp.1.2.one_lt.le, hp.2⟩
      _ = z := by simp
  have hbig : #{p ∈ {p ∈ Ioc x (x + y) | p.Prime} | ¬ p ≤ z} ≤
      #{n ∈ Ioc x (x + y) | Nat.Coprime (primorial z) n} := by
    refine card_le_card fun p hp => ?_
    simp only [mem_filter] at hp ⊢
    exact ⟨hp.1.1, coprime_of_prime_gt hp.1.2 (not_le.mp hp.2)⟩
  have hsift : s.siftedSum = #{n ∈ Ioc x (x + y) | Nat.Coprime (primorial z) n} := by
    simp only [siftedSum, s, intervalSieve]
    rw [sum_boole]
  -- the fundamental theorem
  have hfund := SelbergFundamental.siftedSum_le s hD.le
  have hS := Ssum_ge x y hD.le
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hmain : s.totalMass / SelbergFundamental.Ssum s D ≤ 2 * y / Real.log D := by
    have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    have hmass : s.totalMass = y := rfl
    rw [hmass, div_le_div_iff₀ (by linarith) hlog]
    nlinarith
  have herr : ∑ d ∈ Nat.divisors s.prodPrimes with ((d : ℕ) : ℝ) ≤ D ^ 2,
      (#(Nat.divisors d) : ℝ) ^ 2 * |s.rem d| ≤ 4 * D ^ 4 := by
    set K := ⌊D ^ 2⌋₊
    have hcard : (#{d ∈ Nat.divisors s.prodPrimes | ((d : ℕ) : ℝ) ≤ D ^ 2} : ℝ) ≤ D ^ 2 := by
      have h1 : #{d ∈ Nat.divisors s.prodPrimes | ((d : ℕ) : ℝ) ≤ D ^ 2} ≤ K := by
        calc _ ≤ #(Icc 1 K) := by
              refine card_le_card fun d hd => ?_
              simp only [mem_filter, Nat.mem_divisors] at hd
              rw [mem_Icc]
              exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hd.1.2),
                Nat.le_floor hd.2⟩
          _ = K := by simp
      calc _ ≤ (K : ℝ) := by exact_mod_cast h1
        _ ≤ D ^ 2 := Nat.floor_le (by positivity)
    calc ∑ d ∈ Nat.divisors s.prodPrimes with ((d : ℕ) : ℝ) ≤ D ^ 2,
          (#(Nat.divisors d) : ℝ) ^ 2 * |s.rem d|
        ≤ ∑ d ∈ Nat.divisors s.prodPrimes with ((d : ℕ) : ℝ) ≤ D ^ 2, 4 * D ^ 2 := by
          refine sum_le_sum fun d hd => ?_
          rw [mem_filter] at hd
          have h1 := abs_rem_le x y z d (Nat.dvd_of_mem_divisors hd.1)
          have h2 := card_divisors_sq_le d
          calc (#(Nat.divisors d) : ℝ) ^ 2 * |s.rem d| ≤ 4 * d * 1 :=
                mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
            _ ≤ 4 * D ^ 2 := by linarith [hd.2]
      _ = (#{d ∈ Nat.divisors s.prodPrimes | ((d : ℕ) : ℝ) ≤ D ^ 2} : ℝ) * (4 * D ^ 2) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ D ^ 2 * (4 * D ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * D ^ 4 := by ring
  have hz : (z : ℝ) ≤ D := Nat.floor_le hD0
  have htot : (#{p ∈ Ioc x (x + y) | p.Prime} : ℝ) ≤ z + s.siftedSum := by
    rw [hsift]
    have : #{p ∈ Ioc x (x + y) | p.Prime} ≤
        z + #{n ∈ Ioc x (x + y) | Nat.Coprime (primorial z) n} := by
      omega
    exact_mod_cast this
  linarith

/-- **Brun–Titchmarsh**, with `D = y^{1/5}`: `π(x + y) - π(x) ≤ 10 y / log y + 5 y^{4/5}`
for `y ≥ 2`. -/
theorem card_primes_le_rpow (x y : ℕ) (hy : 2 ≤ y) :
    (#{p ∈ Ioc x (x + y) | p.Prime} : ℝ) ≤
      10 * y / Real.log y + 5 * (y : ℝ) ^ ((4 : ℝ) / 5) := by
  have hy1 : (1 : ℝ) < y := by exact_mod_cast hy
  have hy0 : (0 : ℝ) < y := by linarith
  set D := (y : ℝ) ^ ((1 : ℝ) / 5)
  have hD : 1 < D := Real.one_lt_rpow hy1 (by norm_num)
  have h := card_primes_le x y hD
  have hlog : Real.log D = Real.log y / 5 := by
    rw [Real.log_rpow hy0]; ring
  have hD4 : D ^ 4 = (y : ℝ) ^ ((4 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
  have hDle : D ≤ (y : ℝ) ^ ((4 : ℝ) / 5) := by
    rw [← hD4]
    have : (1 : ℝ) ≤ D := hD.le
    nlinarith [pow_le_pow_right₀ this (by norm_num : 1 ≤ 4)]
  rw [hlog, hD4] at h
  have e : 2 * (y : ℝ) / (Real.log y / 5) = 10 * y / Real.log y := by
    field_simp; ring
  rw [e] at h
  linarith

end BrunTitchmarsh
