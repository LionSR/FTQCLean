/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.BrunTitchmarsh
import Mathlib.Data.Int.CardIntervalMod

/-!
# An upper bound for twin primes from the Selberg sieve

For every `D > 1`, the number of primes `p < N` with `p + 2` also prime is at most
`D + 72 N / (log D)² + 8 D⁵`; with `D = N^{1/10}` this gives

`#{p < N | p, p + 2 prime} ≤ 7200 N / (log N)² + 9 √N`,

the correct order `N / log² N` (Brun, 1919; here via Selberg's `Λ²` sieve).

## Proof

Sift the products `n (n + 2)`, `n < N`, by the odd primes `≤ z = ⌊D⌋` (the product `P`).
A twin prime pair `p, p + 2` with `p > z` survives, so the twin primes are at most
`z + #{n < N | (n (n + 2), P) = 1}`.

* **Local densities.** For odd `d`, `d ∣ n (n + 2)` iff `a ∣ n` and `d / a ∣ n + 2` for the unique
  `a = (d, n)` (`card_dvd_eq_sum`). Each pair of conditions is one residue class modulo `d` by the
  Chinese remainder theorem (`card_crt`), so `#{n < N | d ∣ n (n + 2)} = τ(d) N / d + R_d` with
  `|R_d| ≤ τ(d)`. Thus `ν(d) = τ(d) / d`, a multiplicative function with `ν(p) = 2/p < 1`.
* **Error term.** `τ(d)² |R_d| ≤ τ(d)³ ≤ 4d · 2D` for `d ≤ D²`, so the error is `≤ 8 D⁵`.
* **Main term.** `S(D) = ∑_{l ∣ P, l ≤ D} g(l) ≥ ∑ τ(l)/l`. Writing a pair of odd squarefree
  `a, b ≤ √D` as `(g a', g b')` with `(a', b') = 1` gives
  `(∑_{a ≤ √D} 1/a)² ≤ (∑ 1/g²) ∑_{(a', b') = 1} 1/(a' b') ≤ 2 ∑ τ(l)/l`, and the odd squarefree
  harmonic sum is `≥ (log D)/6`. Hence `S(D) ≥ (log D)² / 72`.

## Main results

* `TwinPrimeSieve.card_crt`: CRT counting in `[0, N)`.
* `TwinPrimeSieve.abs_rem_le`: `|R_d| ≤ τ(d)`.
* `TwinPrimeSieve.Ssum_ge`: `S(D) ≥ (log D)² / 72`.
* `TwinPrimeSieve.card_twin_primes_le`, `TwinPrimeSieve.card_twin_primes_le_log_sq`.
-/

open Finset ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius

namespace TwinPrimeSieve

/-- The product of the odd primes `≤ z`. -/
def oddPrimorial (z : ℕ) : ℕ := ∏ p ∈ {p ∈ range (z + 1) | p.Prime ∧ p ≠ 2}, p

lemma oddPrimorial_dvd (z : ℕ) : oddPrimorial z ∣ primorial z := by
  refine prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  simp only [mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

lemma squarefree_oddPrimorial (z : ℕ) : Squarefree (oddPrimorial z) :=
  (squarefree_primorial z).squarefree_of_dvd (oddPrimorial_dvd z)

lemma oddPrimorial_pos (z : ℕ) : 0 < oddPrimorial z :=
  Nat.pos_of_dvd_of_pos (oddPrimorial_dvd z) (primorial_pos z) |>.trans_le le_rfl

lemma not_two_dvd_oddPrimorial (z : ℕ) : ¬ 2 ∣ oddPrimorial z := by
  intro h
  obtain ⟨q, hq, h2q⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
  rw [mem_filter] at hq
  exact hq.2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq.2.1).mp h2q).symm

lemma dvd_oddPrimorial {l z : ℕ} (hl : Squarefree l) (hodd : ¬ 2 ∣ l) (hlz : l ≤ z) :
    l ∣ oddPrimorial z := by
  rw [← Nat.prod_primeFactors_of_squarefree hl, oddPrimorial]
  refine prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  rw [mem_filter, mem_range]
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpl := Nat.le_of_mem_primeFactors hp
  refine ⟨by omega, hp', fun h => hodd ?_⟩
  rw [← h]; exact Nat.dvd_of_mem_primeFactors hp

/-- Numbers `≡ c (mod r)` in `[0, N)`: `N / r + θ`, `|θ| ≤ 1`. -/
lemma abs_card_modEq_sub_le (N r c : ℕ) (hr : 0 < r) :
    |(#{n ∈ range N | n ≡ c [MOD r]} : ℝ) - N / r| ≤ 1 := by
  have h := Nat.count_modEq_card N hr c
  rw [Nat.count_eq_card_filter_range] at h
  have ht : (if c % r < N % r then 1 else 0) ≤ 1 := by split_ifs <;> omega
  generalize (if c % r < N % r then 1 else 0) = t at h ht
  rw [h]
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have a1 : ((N / r : ℕ) : ℝ) ≤ (N : ℝ) / r := Nat.cast_div_le
  have a2 : (N : ℝ) / r - 1 < ((N / r : ℕ) : ℝ) := by
    have hb : (N : ℝ) < ((N / r : ℕ) : ℝ) * r + r := by exact_mod_cast Nat.lt_div_mul_add hr
    rw [div_sub_one hr'.ne', div_lt_iff₀ hr']; linarith
  have ht' : (t : ℝ) ≤ 1 := by exact_mod_cast ht
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  push_cast
  rw [abs_le]; constructor <;> linarith

/-- Two coprime congruence conditions combine into one modulo the product. -/
lemma card_crt (N a b : ℕ) (hab : Nat.Coprime a b) (ha : 0 < a) (hb : 0 < b) :
    |(#{n ∈ range N | a ∣ n ∧ b ∣ n + 2} : ℝ) - N / (a * b)| ≤ 1 := by
  obtain ⟨c, hca, hcb⟩ := Nat.chineseRemainder hab 0 (2 * b - 2)
  have e : {n ∈ range N | a ∣ n ∧ b ∣ n + 2} = {n ∈ range N | n ≡ c [MOD a * b]} := by
    refine filter_congr fun n _ => ?_
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hab]
    have h1 : a ∣ n ↔ n ≡ c [MOD a] := by
      rw [← Nat.modEq_zero_iff_dvd]
      exact ⟨fun h => h.trans hca.symm, fun h => h.trans hca⟩
    have h2 : b ∣ n + 2 ↔ n ≡ c [MOD b] := by
      have hb2 : 2 * b - 2 + 2 = 2 * b := by omega
      have h0 : 2 * b ≡ 0 [MOD b] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left b 2)
      constructor
      · intro h
        refine Nat.ModEq.trans ?_ hcb.symm
        refine Nat.ModEq.add_right_cancel' 2 ?_
        rw [hb2]
        exact (Nat.modEq_zero_iff_dvd.mpr h).trans h0.symm
      · intro h
        have h3 : n + 2 ≡ 2 * b - 2 + 2 [MOD b] := (h.trans hcb).add_right 2
        rw [hb2] at h3
        exact Nat.modEq_zero_iff_dvd.mp (h3.trans h0)
    rw [h1, h2]
  rw [e]
  have := abs_card_modEq_sub_le N (a * b) c (Nat.mul_pos ha hb)
  push_cast at this
  exact this

/-- For odd `d`, `d ∣ n (n + 2)` splits uniquely as `a ∣ n`, `d / a ∣ n + 2` with `a = (d, n)`. -/
lemma card_dvd_eq_sum (N d : ℕ) (hd0 : 0 < d) (hodd : ¬ 2 ∣ d) :
    #{n ∈ range N | d ∣ n * (n + 2)} =
      ∑ a ∈ d.divisors, #{n ∈ range N | a ∣ n ∧ d / a ∣ n + 2} := by
  rw [card_eq_sum_card_fiberwise (f := fun n => Nat.gcd d n) (t := d.divisors)
    (fun n _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left d n, hd0.ne'⟩)]
  refine sum_congr rfl fun a ha => ?_
  rw [filter_filter]
  refine congrArg card (filter_congr fun n _ => ?_)
  have had : a ∣ d := Nat.dvd_of_mem_divisors ha
  constructor
  · rintro ⟨hdvd, rfl⟩
    refine ⟨Nat.gcd_dvd_right d n, ?_⟩
    have hg0 : 0 < Nat.gcd d n := Nat.gcd_pos_of_pos_left n hd0
    have hcop := Nat.coprime_div_gcd_div_gcd hg0
    refine hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg0 ?_)
    rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right d n),
      Nat.mul_div_cancel' (Nat.gcd_dvd_left d n)]
    exact hdvd
  · rintro ⟨han, hb⟩
    refine ⟨?_, Nat.dvd_antisymm ?_ (Nat.dvd_gcd had han)⟩
    · rw [← Nat.mul_div_cancel' had]; exact mul_dvd_mul han hb
    · have hcop : Nat.Coprime (Nat.gcd d n) (d / a) := by
        have hcn : Nat.gcd (Nat.gcd d n) (d / a) ∣ n :=
          (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right d n)
        have hcn2 : Nat.gcd (Nat.gcd d n) (d / a) ∣ n + 2 := (Nat.gcd_dvd_right _ _).trans hb
        have hc2 : Nat.gcd (Nat.gcd d n) (d / a) ∣ 2 := (Nat.dvd_add_right hcn).mp hcn2
        have hcd : Nat.gcd (Nat.gcd d n) (d / a) ∣ d :=
          (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left d n)
        rcases (Nat.dvd_prime Nat.prime_two).mp hc2 with h | h
        · exact h
        · rw [h] at hcd; exact absurd hcd hodd
      refine hcop.dvd_of_dvd_mul_right (k := Nat.gcd d n) ?_
      rw [Nat.mul_div_cancel' had]
      exact Nat.gcd_dvd_left d n

/-- `n ↦ τ(n) / n`. -/
noncomputable def tauInv : ArithmeticFunction ℝ := ⟨fun n => (#n.divisors : ℝ) / n, by simp⟩

lemma tauInv_apply (n : ℕ) : tauInv n = (#n.divisors : ℝ) / n := rfl

lemma tauInv_mult : tauInv.IsMultiplicative := by
  refine ⟨by simp [tauInv_apply], fun {m n} hmn => ?_⟩
  simp only [tauInv_apply, Nat.Coprime.card_divisors_mul hmn, Nat.cast_mul]
  rw [mul_div_mul_comm]

lemma tauInv_prime {p : ℕ} (hp : p.Prime) : tauInv p = 2 / p := by
  rw [tauInv_apply, Nat.Prime.divisors hp, card_pair hp.one_lt.ne]
  norm_num

lemma prime_ge_three {p z : ℕ} (hp : p.Prime) (hpP : p ∣ oddPrimorial z) : 3 ≤ p := by
  have h2 := hp.two_le
  have hne : p ≠ 2 := fun h => not_two_dvd_oddPrimorial z (h ▸ hpP)
  omega

/-- The twin-prime sieve problem: `{n (n + 2) : n < N}` sifted by the odd primes `≤ z`. -/
noncomputable def twinSieve (N z : ℕ) : BoundingSieve where
  support := (range N).image fun n => n * (n + 2)
  prodPrimes := oddPrimorial z
  prodPrimes_squarefree := squarefree_oddPrimorial z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := N
  nu := tauInv
  nu_mult := tauInv_mult
  nu_pos_of_prime := fun p hp _ => by
    rw [tauInv_prime hp]; exact div_pos two_pos (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp hpP => by
    rw [tauInv_prime hp]
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast prime_ge_three hp hpP
    rw [div_lt_one (by linarith)]; linarith

lemma inj : Function.Injective fun n : ℕ => n * (n + 2) := by
  refine StrictMono.injective fun a b hab => ?_
  exact Nat.mul_lt_mul'' hab (by omega)

/-- `|R_d| ≤ τ(d)` for the twin-prime sieve. -/
lemma abs_rem_le (N z d : ℕ) (hd : d ∣ (twinSieve N z).prodPrimes) :
    |(twinSieve N z).rem d| ≤ #d.divisors := by
  have hP : d ∣ oddPrimorial z := hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hP (oddPrimorial_pos z)
  have hodd : ¬ 2 ∣ d := fun h => not_two_dvd_oddPrimorial z (h.trans hP)
  have hsq : Squarefree d := (squarefree_oddPrimorial z).squarefree_of_dvd hP
  have hms : (twinSieve N z).multSum d = #{n ∈ range N | d ∣ n * (n + 2)} := by
    simp only [multSum, twinSieve]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_image,
      card_image_of_injective _ inj]
  have hrem : (twinSieve N z).rem d =
      ∑ a ∈ d.divisors, ((#{n ∈ range N | a ∣ n ∧ d / a ∣ n + 2} : ℝ) - N / d) := by
    rw [rem, hms, card_dvd_eq_sum N d hd0 hodd, sum_sub_distrib, sum_const, nsmul_eq_mul]
    simp only [twinSieve, tauInv_apply]
    push_cast
    ring
  rw [hrem]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ a ∈ d.divisors, |(#{n ∈ range N | a ∣ n ∧ d / a ∣ n + 2} : ℝ) - N / d| ≤ 1 := by
    intro a ha
    have had : a ∣ d := Nat.dvd_of_mem_divisors ha
    have hmul : a * (d / a) = d := Nat.mul_div_cancel' had
    have hcop : Nat.Coprime a (d / a) :=
      Nat.coprime_of_squarefree_mul (by rw [hmul]; exact hsq)
    have ha0 : 0 < a := Nat.pos_of_dvd_of_pos had hd0
    have hb0 : 0 < d / a := Nat.div_pos (Nat.le_of_dvd hd0 had) ha0
    have h := card_crt N a (d / a) hcop ha0 hb0
    have e : (a : ℝ) * ((d / a : ℕ) : ℝ) = d := by exact_mod_cast hmul
    rwa [e] at h
  refine (sum_le_sum this).trans ?_
  simp

/-- The odd squarefree numbers in `[1, M]`. -/
def oddSqfree (M : ℕ) : Finset ℕ := {k ∈ Icc 1 M | Squarefree k ∧ ¬ 2 ∣ k}

/-- Even squarefree numbers are twice odd squarefree numbers, so
`∑_{k ≤ M sqfree} 1/k ≤ (3/2) ∑_{k ≤ M odd sqfree} 1/k`. -/
lemma sum_sqfree_le (M : ℕ) :
    ∑ k ∈ Icc 1 M with Squarefree k, (1 : ℝ) / k ≤
      3 / 2 * ∑ k ∈ oddSqfree M, (1 : ℝ) / k := by
  classical
  rw [← sum_filter_add_sum_filter_not _ (fun k => ¬ 2 ∣ k), filter_filter]
  have hO : {k ∈ Icc 1 M | Squarefree k ∧ ¬ 2 ∣ k} = oddSqfree M := rfl
  rw [hO]
  have hsub : {k ∈ {k ∈ Icc 1 M | Squarefree k} | ¬ ¬ 2 ∣ k} ⊆
      (oddSqfree M).image fun j : ℕ => 2 * j := by
    intro k hk
    simp only [mem_filter, mem_Icc, not_not] at hk
    obtain ⟨⟨⟨hk1, hkM⟩, hsq⟩, j, rfl⟩ := hk
    rw [mem_image]
    refine ⟨j, ?_, rfl⟩
    simp only [oddSqfree, mem_filter, mem_Icc]
    refine ⟨⟨by omega, by omega⟩, hsq.squarefree_of_dvd (dvd_mul_left j 2), fun h2 => ?_⟩
    have h4 : 2 * 2 ∣ 2 * j := mul_dvd_mul_left 2 h2
    exact absurd (hsq 2 h4) (by decide)
  have heven : ∑ k ∈ {k ∈ {k ∈ Icc 1 M | Squarefree k} | ¬ ¬ 2 ∣ k}, (1 : ℝ) / k ≤
      1 / 2 * ∑ k ∈ oddSqfree M, (1 : ℝ) / k := by
    calc _ ≤ ∑ k ∈ (oddSqfree M).image (fun j : ℕ => 2 * j), (1 : ℝ) / (k : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ j ∈ oddSqfree M, (1 : ℝ) / ((2 * j : ℕ) : ℝ) :=
          sum_image fun a _ b _ h => by simpa using h
      _ = 1 / 2 * ∑ k ∈ oddSqfree M, (1 : ℝ) / k := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          push_cast
          rw [one_div_mul_one_div]
  linarith

/-- `log D / 6 ≤ ∑_{a ≤ √D odd squarefree} 1/a`. -/
lemma log_le_sum_oddSqfree {D : ℝ} (hD : 1 ≤ D) :
    Real.log D / 6 ≤ ∑ a ∈ oddSqfree ⌊Real.sqrt D⌋₊, (1 : ℝ) / a := by
  set M := ⌊Real.sqrt D⌋₊
  have h1 := BrunTitchmarsh.harmonic_le_two_sqfree M
  have h2 := sum_sqfree_le M
  have hlog := log_add_one_le_harmonic M
  rw [harmonic_eq_sum_Icc] at hlog
  push_cast at hlog
  simp only [← one_div] at hlog
  have hsD : Real.sqrt D < M + 1 := Nat.lt_floor_add_one _
  have hs0 : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by linarith)
  have hlogD : Real.log D = 2 * Real.log (Real.sqrt D) := by
    rw [← Real.log_rpow hs0, Real.rpow_two, Real.sq_sqrt (by linarith)]
  have hl : Real.log (Real.sqrt D) ≤ Real.log (M + 1) := Real.log_le_log hs0 hsD.le
  linarith

/-- `g(l) ≥ ν(l) = τ(l)/l` for `l ∣ P`. -/
lemma tau_le_selbergTerms (N z l : ℕ) (hl : l ∣ (twinSieve N z).prodPrimes) :
    (#l.divisors : ℝ) / l ≤ (twinSieve N z).selbergTerms l := by
  rw [selbergTerms_apply]
  have hν : (twinSieve N z).nu l = (#l.divisors : ℝ) / l := tauInv_apply l
  rw [hν]
  refine le_mul_of_one_le_right (by positivity) ?_
  refine one_le_prod₀ fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpP : p ∣ (twinSieve N z).prodPrimes := (Nat.dvd_of_mem_primeFactors hp).trans hl
  have h0 := (twinSieve N z).nu_pos_of_prime p hp' hpP
  have h1 := (twinSieve N z).nu_lt_one_of_prime p hp' hpP
  rw [one_le_inv₀ (by linarith)]
  linarith

/-- **The main-term bound**: `S(D) ≥ (log D)² / 72`. -/
lemma Ssum_ge (N : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    Real.log D ^ 2 / 72 ≤ SelbergFundamental.Ssum (twinSieve N ⌊D⌋₊) D := by
  classical
  set s := twinSieve N ⌊D⌋₊
  set M := ⌊Real.sqrt D⌋₊
  set A := oddSqfree M
  set Q := {q ∈ A ×ˢ A | Nat.Coprime q.1 q.2}
  have hMs : (M : ℝ) ≤ Real.sqrt D := Nat.floor_le (Real.sqrt_nonneg _)
  have hM2 : (M : ℝ) ^ 2 ≤ D := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg M) hMs 2
    rwa [Real.sq_sqrt (by linarith)] at this
  have hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M ∧ Squarefree a ∧ ¬ 2 ∣ a := by
    intro a ha
    simp only [A, oddSqfree, mem_filter, mem_Icc] at ha
    exact ⟨ha.1.1, ha.1.2, ha.2.1, ha.2.2⟩
  -- Step A: the square as a double sum
  have hsq : (∑ a ∈ A, (1 : ℝ) / a) ^ 2 = ∑ x ∈ A ×ˢ A, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) := by
    rw [sq, sum_mul_sum, sum_product]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    push_cast; rw [one_div_mul_one_div]
  -- Step B: remove the gcd
  set φ : ℕ × (ℕ × ℕ) → ℕ × ℕ := fun y => (y.1 * y.2.1, y.1 * y.2.2)
  have hsub : A ×ˢ A ⊆ (Icc 1 M ×ˢ Q).image φ := by
    rintro ⟨a, b⟩ hx
    rw [mem_product] at hx
    obtain ⟨ha1, haM, hasq, haodd⟩ := hA a hx.1
    obtain ⟨hb1, hbM, hbsq, hbodd⟩ := hA b hx.2
    have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha1
    have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
    have hgb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    rw [mem_image]
    refine ⟨(Nat.gcd a b, (a / Nat.gcd a b, b / Nat.gcd a b)), ?_, ?_⟩
    · simp only [Q, A, mem_product, mem_filter, oddSqfree, mem_Icc]
      have hgM : Nat.gcd a b ≤ M := (Nat.le_of_dvd ha1 hga).trans haM
      refine ⟨⟨by omega, hgM⟩, ⟨⟨⟨Nat.div_pos (Nat.le_of_dvd ha1 hga) hg0,
        (Nat.div_le_self a _).trans haM⟩, hasq.squarefree_of_dvd (Nat.div_dvd_of_dvd hga),
        fun h => haodd (h.trans (Nat.div_dvd_of_dvd hga))⟩,
        ⟨⟨Nat.div_pos (Nat.le_of_dvd hb1 hgb) hg0, (Nat.div_le_self b _).trans hbM⟩,
        hbsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hgb),
        fun h => hbodd (h.trans (Nat.div_dvd_of_dvd hgb))⟩⟩,
        Nat.coprime_div_gcd_div_gcd hg0⟩
    · simp only [φ, Nat.mul_div_cancel' hga, Nat.mul_div_cancel' hgb]
  have hC : ∑ x ∈ A ×ˢ A, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) ≤
      2 * ∑ q ∈ Q, (1 : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) := by
    calc ∑ x ∈ A ×ˢ A, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ)
        ≤ ∑ x ∈ (Icc 1 M ×ˢ Q).image φ, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ y ∈ Icc 1 M ×ˢ Q, (1 : ℝ) / (((φ y).1 * (φ y).2 : ℕ) : ℝ) :=
          sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = (∑ g ∈ Icc 1 M, (1 : ℝ) / (g : ℝ) ^ 2) *
            ∑ q ∈ Q, (1 : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) := by
          rw [sum_mul_sum, sum_product]
          refine sum_congr rfl fun g _ => sum_congr rfl fun q _ => ?_
          simp only [φ]
          push_cast
          rw [one_div_mul_one_div]; ring_nf
      _ ≤ 2 * ∑ q ∈ Q, (1 : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (BrunTitchmarsh.sum_inv_sq_le M)
            (sum_nonneg fun _ _ => by positivity)
  -- Step D: fibre over `l = a' b'`
  have hmaps : ∀ q ∈ Q, q.1 * q.2 ∈ SelbergFundamental.T s D := by
    intro q hq
    simp only [Q, mem_filter, mem_product] at hq
    obtain ⟨ha1, haM, hasq, haodd⟩ := hA q.1 hq.1.1
    obtain ⟨hb1, hbM, hbsq, hbodd⟩ := hA q.2 hq.1.2
    have hle : ((q.1 * q.2 : ℕ) : ℝ) ≤ D := by
      have : q.1 * q.2 ≤ M * M := Nat.mul_le_mul haM hbM
      have h' : ((q.1 * q.2 : ℕ) : ℝ) ≤ (M : ℝ) * M := by exact_mod_cast this
      nlinarith
    simp only [SelbergFundamental.T, mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, (oddPrimorial_pos _).ne'⟩, hle⟩
    refine dvd_oddPrimorial (Nat.squarefree_mul_iff.mpr ⟨hq.2, hasq, hbsq⟩) ?_
      (Nat.le_floor hle)
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h with h | h
    · exact haodd h
    · exact hbodd h
  have hD' : ∑ q ∈ Q, (1 : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) ≤
      ∑ l ∈ SelbergFundamental.T s D, (#l.divisors : ℝ) / l := by
    rw [← sum_fiberwise_of_maps_to' hmaps (fun l : ℕ => (1 : ℝ) / l)]
    refine sum_le_sum fun l hl => ?_
    rw [sum_const, nsmul_eq_mul, ← mul_one_div (#l.divisors : ℝ)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hl0 : l ≠ 0 := (Nat.pos_of_mem_divisors (mem_filter.mp hl).1).ne'
    have : #{q ∈ Q | q.1 * q.2 = l} ≤ #l.divisors := by
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro q hq
        simp only [coe_filter, Set.mem_ofPred_eq] at hq
        simp only [Nat.mem_divisors, mem_coe]
        exact ⟨by rw [← hq.2]; exact dvd_mul_right _ _, hl0⟩
      · intro q hq q' hq' h
        simp only [coe_filter, Set.mem_ofPred_eq] at hq hq'
        have hq1 : 0 < q.1 := by
          simp only [Q, mem_filter, mem_product] at hq; exact (hA q.1 hq.1.1.1).1
        refine Prod.ext h (Nat.eq_of_mul_eq_mul_left hq1 ?_)
        rw [hq.2]; rw [h] at ⊢; exact hq'.2.symm
    exact_mod_cast this
  have hE : ∑ l ∈ SelbergFundamental.T s D, (#l.divisors : ℝ) / l ≤
      SelbergFundamental.Ssum s D :=
    sum_le_sum fun l hl => tau_le_selbergTerms N _ l (SelbergFundamental.mem_T_dvd s hl)
  have hlow := log_le_sum_oddSqfree hD
  have hlog0 : 0 ≤ Real.log D := Real.log_nonneg hD
  have hsq' : (Real.log D / 6) ^ 2 ≤ (∑ a ∈ A, (1 : ℝ) / a) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlow 2
  nlinarith

lemma card_divisors_le_of_le {d : ℕ} {D : ℝ} (hD : 0 ≤ D) (hd : (d : ℝ) ≤ D ^ 2) :
    (#d.divisors : ℝ) ≤ 2 * D := by
  have h1 : (#d.divisors : ℝ) ≤ 2 * (Nat.sqrt d : ℝ) := by
    exact_mod_cast BrunTitchmarsh.card_divisors_le d
  have h2 : ((Nat.sqrt d : ℕ) : ℝ) ^ 2 ≤ d := by exact_mod_cast Nat.sqrt_le' d
  have h3 : (Nat.sqrt d : ℝ) ≤ D := by
    by_contra h
    push Not at h
    nlinarith
  linarith

/-- **Twin primes via the Selberg sieve** (explicit form): for every `D > 1`, the number of
primes `p < N` with `p + 2` prime is at most `D + 72 N / (log D)² + 8 D⁵`. -/
theorem card_twin_primes_le (N : ℕ) {D : ℝ} (hD : 1 < D) :
    (#{p ∈ range N | p.Prime ∧ (p + 2).Prime} : ℝ) ≤
      D + 72 * N / Real.log D ^ 2 + 8 * D ^ 5 := by
  set z := ⌊D⌋₊
  set s := twinSieve N z
  have hD0 : (0 : ℝ) ≤ D := by linarith
  have hsplit := card_filter_add_card_filter_not (s := {p ∈ range N | p.Prime ∧ (p + 2).Prime})
    (fun p => p ≤ z)
  have hsmall : #{p ∈ {p ∈ range N | p.Prime ∧ (p + 2).Prime} | p ≤ z} ≤ z := by
    calc _ ≤ #(Icc 1 z) := by
          refine card_le_card fun p hp => ?_
          simp only [mem_filter] at hp
          rw [mem_Icc]; exact ⟨hp.1.2.1.one_lt.le, hp.2⟩
      _ = z := by simp
  have hbig : #{p ∈ {p ∈ range N | p.Prime ∧ (p + 2).Prime} | ¬ p ≤ z} ≤
      #{n ∈ range N | Nat.Coprime (oddPrimorial z) (n * (n + 2))} := by
    refine card_le_card fun p hp => ?_
    simp only [mem_filter] at hp ⊢
    refine ⟨hp.1.1, Nat.Coprime.mul_right ?_ ?_⟩
    · exact (BrunTitchmarsh.coprime_of_prime_gt hp.1.2.1 (not_le.mp hp.2)).coprime_dvd_left
        (oddPrimorial_dvd z)
    · exact (BrunTitchmarsh.coprime_of_prime_gt hp.1.2.2 (by omega)).coprime_dvd_left
        (oddPrimorial_dvd z)
  have hsift : s.siftedSum = #{n ∈ range N | Nat.Coprime (oddPrimorial z) (n * (n + 2))} := by
    simp only [siftedSum, s, twinSieve]
    rw [sum_image fun x _ y _ h => inj h, sum_boole]
  have hfund := SelbergFundamental.siftedSum_le s hD.le
  have hS := Ssum_ge N hD.le
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hmain : s.totalMass / SelbergFundamental.Ssum s D ≤ 72 * N / Real.log D ^ 2 := by
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hmass : s.totalMass = N := rfl
    have hl2 : 0 < Real.log D ^ 2 := by positivity
    rw [hmass, div_le_div_iff₀ (by linarith) hl2]
    nlinarith
  have herr : ∑ d ∈ Nat.divisors s.prodPrimes with ((d : ℕ) : ℝ) ≤ D ^ 2,
      (#(Nat.divisors d) : ℝ) ^ 2 * |s.rem d| ≤ 8 * D ^ 5 := by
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
        ≤ ∑ d ∈ Nat.divisors s.prodPrimes with ((d : ℕ) : ℝ) ≤ D ^ 2, 8 * D ^ 3 := by
          refine sum_le_sum fun d hd => ?_
          rw [mem_filter] at hd
          have h1 := abs_rem_le N z d (Nat.dvd_of_mem_divisors hd.1)
          have h2 := BrunTitchmarsh.card_divisors_sq_le d
          have h3 := card_divisors_le_of_le hD0 hd.2
          calc (#(Nat.divisors d) : ℝ) ^ 2 * |s.rem d| ≤ (4 * d) * (2 * D) :=
                mul_le_mul h2 (h1.trans h3) (abs_nonneg _) (by positivity)
            _ ≤ (4 * D ^ 2) * (2 * D) := by nlinarith [hd.2]
            _ = 8 * D ^ 3 := by ring
      _ = (#{d ∈ Nat.divisors s.prodPrimes | ((d : ℕ) : ℝ) ≤ D ^ 2} : ℝ) * (8 * D ^ 3) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ D ^ 2 * (8 * D ^ 3) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 8 * D ^ 5 := by ring
  have hz : (z : ℝ) ≤ D := Nat.floor_le hD0
  have htot : (#{p ∈ range N | p.Prime ∧ (p + 2).Prime} : ℝ) ≤ z + s.siftedSum := by
    rw [hsift]
    have : #{p ∈ range N | p.Prime ∧ (p + 2).Prime} ≤
        z + #{n ∈ range N | Nat.Coprime (oddPrimorial z) (n * (n + 2))} := by
      omega
    exact_mod_cast this
  linarith

/-- **Twin primes have density `O(N / log² N)`**: with `D = N^{1/10}`, the number of twin primes
below `N` is at most `7200 N / (log N)² + 9 √N`, for `N ≥ 2`. -/
theorem card_twin_primes_le_log_sq (N : ℕ) (hN : 2 ≤ N) :
    (#{p ∈ range N | p.Prime ∧ (p + 2).Prime} : ℝ) ≤
      7200 * N / Real.log N ^ 2 + 9 * Real.sqrt N := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set D := (N : ℝ) ^ ((1 : ℝ) / 10)
  have hD : 1 < D := Real.one_lt_rpow hN1 (by norm_num)
  have h := card_twin_primes_le N hD
  have hlog : Real.log D = Real.log N / 10 := by
    rw [Real.log_rpow hN0]; ring
  have hD5 : D ^ 5 = Real.sqrt N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hDle : D ≤ Real.sqrt N := by
    rw [← hD5]
    have : (1 : ℝ) ≤ D := hD.le
    nlinarith [pow_le_pow_right₀ this (by norm_num : 1 ≤ 5)]
  rw [hlog, hD5] at h
  have e : 72 * (N : ℝ) / (Real.log N / 10) ^ 2 = 7200 * N / Real.log N ^ 2 := by
    rw [div_pow]; field_simp; ring
  rw [e] at h
  linarith

end TwinPrimeSieve
