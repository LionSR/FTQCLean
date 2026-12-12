/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.TwinPrimeSieve

/-!
# An upper bound for Goldbach representations from the Selberg sieve

Let `G(K) = #{p ≤ K/2 | p, K - p prime}`. We show

`G(K) ≤ 3200 H(2K)² K / (log K)² + 9 √K`, where `H(n) = ∏_{p ∣ n} (1 + 1/p)`,

the correct order of magnitude (`GoldbachSieve.G_le_log_sq`). This is the sieve input for
Schnirelmann's theorem that every integer is a sum of boundedly many primes.

## Proof

Sift `n (K - n)`, `n ≤ K/2`, by the primes `p ≤ z` with `p ∤ 2K` (`goldSieve`), as in
`TwinPrimeSieve`.

* **Local densities.** For `d` coprime to `K`, `d ∣ n (K - n)` iff `a ∣ n` and `d/a ∣ K - n` for
  the unique `a = (d, n)`. By CRT the density is `ν(d) = τ(d)/d` with remainder `|R_d| ≤ τ(d)`.
* **Main term.** As for twin primes, `S(D) ≥ ½ (∑_{a ≤ √D} 1/a)²` over squarefree `a` coprime
  to `2K`. Every squarefree `k` factors as `(k, n) · k/(k, n)`, so this restricted harmonic sum
  loses at most a factor `∑_{a ∣ n squarefree} 1/a ≤ H(n)` (`sum_sqfree_le`). Hence
  `S(D) ≥ (log D)² / (32 H(2K)²)`.
-/

open Finset ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius

namespace GoldbachSieve

open TwinPrimeSieve

/-- The sieving primes: primes `≤ z` not dividing `2K`. -/
def sievePrimes (K z : ℕ) : Finset ℕ := {p ∈ range (z + 1) | p.Prime ∧ ¬ p ∣ 2 * K}

/-- Their product. -/
def P (K z : ℕ) : ℕ := ∏ p ∈ sievePrimes K z, p

lemma P_dvd (K z : ℕ) : P K z ∣ primorial z := by
  refine prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  simp only [sievePrimes, mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

lemma squarefree_P (K z : ℕ) : Squarefree (P K z) :=
  (squarefree_primorial z).squarefree_of_dvd (P_dvd K z)

lemma P_pos (K z : ℕ) : 0 < P K z :=
  Nat.pos_of_dvd_of_pos (P_dvd K z) (primorial_pos z)

lemma coprime_P (K z : ℕ) : Nat.Coprime (P K z) (2 * K) := by
  refine Nat.Coprime.prod_left fun p hp => ?_
  simp only [sievePrimes, mem_filter] at hp
  exact (Nat.Prime.coprime_iff_not_dvd hp.2.1).mpr hp.2.2

lemma dvd_P {K l z : ℕ} (hl : Squarefree l) (hcop : Nat.Coprime l (2 * K)) (hlz : l ≤ z) :
    l ∣ P K z := by
  rw [← Nat.prod_primeFactors_of_squarefree hl, P]
  refine prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  simp only [sievePrimes, mem_filter, mem_range]
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpl := Nat.le_of_mem_primeFactors hp
  refine ⟨by omega, hp', ?_⟩
  exact (Nat.Prime.coprime_iff_not_dvd hp').mp
    (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))

lemma prime_ge_three {K p z : ℕ} (hp : p.Prime) (hpP : p ∣ P K z) : 3 ≤ p := by
  have h2 := hp.two_le
  have hne : p ≠ 2 := by
    rintro rfl
    have := (coprime_P K z).coprime_dvd_left hpP
    exact absurd (Nat.Coprime.eq_one_of_dvd this (dvd_mul_right 2 K)) (by norm_num)
  omega

/-- Two coprime congruence conditions `a ∣ n`, `b ∣ K - n` combine into one class. -/
lemma card_crt (M K a b : ℕ) (hMK : M ≤ K + 1) (hab : Nat.Coprime a b) (ha : 0 < a)
    (hb : 0 < b) : |(#{n ∈ range M | a ∣ n ∧ b ∣ K - n} : ℝ) - M / (a * b)| ≤ 1 := by
  obtain ⟨c, hca, hcb⟩ := Nat.chineseRemainder hab 0 K
  have e : {n ∈ range M | a ∣ n ∧ b ∣ K - n} = {n ∈ range M | n ≡ c [MOD a * b]} := by
    refine filter_congr fun n hn => ?_
    have hnK : n ≤ K := by rw [mem_range] at hn; omega
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hab]
    have h1 : a ∣ n ↔ n ≡ c [MOD a] := by
      rw [← Nat.modEq_zero_iff_dvd]
      exact ⟨fun h => h.trans hca.symm, fun h => h.trans hca⟩
    have h2 : b ∣ K - n ↔ n ≡ c [MOD b] := by
      rw [← Nat.modEq_iff_dvd' hnK]
      exact ⟨fun h => h.trans hcb.symm, fun h => h.trans hcb⟩
    rw [h1, h2]
  rw [e]
  have := abs_card_modEq_sub_le M (a * b) c (Nat.mul_pos ha hb)
  push_cast at this
  exact this

/-- For `d` coprime to `K`, `d ∣ n (K - n)` splits uniquely as `a ∣ n`, `d / a ∣ K - n`. -/
lemma card_dvd_eq_sum (M K d : ℕ) (hMK : M ≤ K + 1) (hd0 : 0 < d) (hcop : Nat.Coprime d K) :
    #{n ∈ range M | d ∣ n * (K - n)} =
      ∑ a ∈ d.divisors, #{n ∈ range M | a ∣ n ∧ d / a ∣ K - n} := by
  rw [card_eq_sum_card_fiberwise (f := fun n => Nat.gcd d n) (t := d.divisors)
    (fun n _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left d n, hd0.ne'⟩)]
  refine sum_congr rfl fun a ha => ?_
  rw [filter_filter]
  refine congrArg card (filter_congr fun n hn => ?_)
  have hnK : n ≤ K := by rw [mem_range] at hn; omega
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
    · have hc : Nat.Coprime (Nat.gcd d n) (d / a) := by
        have hcn : Nat.gcd (Nat.gcd d n) (d / a) ∣ n :=
          (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right d n)
        have hcn2 : Nat.gcd (Nat.gcd d n) (d / a) ∣ K - n := (Nat.gcd_dvd_right _ _).trans hb
        have hcK : Nat.gcd (Nat.gcd d n) (d / a) ∣ K := by
          have := Nat.dvd_add hcn hcn2
          rwa [Nat.add_sub_cancel' hnK] at this
        have hcd : Nat.gcd (Nat.gcd d n) (d / a) ∣ d :=
          (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left d n)
        exact Nat.eq_one_of_dvd_coprimes hcop hcd hcK
      refine hc.dvd_of_dvd_mul_right (k := Nat.gcd d n) ?_
      rw [Nat.mul_div_cancel' had]
      exact Nat.gcd_dvd_left d n

/-- The Goldbach sieve problem: `{n (K - n) : n ≤ K / 2}` sifted by the primes `≤ z` not
dividing `2K`. -/
noncomputable def goldSieve (K z : ℕ) : BoundingSieve where
  support := (range (K / 2 + 1)).image fun n => n * (K - n)
  prodPrimes := P K z
  prodPrimes_squarefree := squarefree_P K z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := ((K / 2 + 1 : ℕ) : ℝ)
  nu := tauInv
  nu_mult := tauInv_mult
  nu_pos_of_prime := fun p hp _ => by
    rw [tauInv_prime hp]; exact div_pos two_pos (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp hpP => by
    rw [tauInv_prime hp]
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast prime_ge_three hp hpP
    rw [div_lt_one (by linarith)]; linarith

lemma injOn (K : ℕ) : Set.InjOn (fun n : ℕ => n * (K - n)) (range (K / 2 + 1) : Set ℕ) := by
  have key : ∀ a b, a < b → b < K / 2 + 1 → a * (K - a) < b * (K - b) := by
    intro a b hab hb
    obtain ⟨t, rfl⟩ : ∃ t, b = a + t + 1 := ⟨b - a - 1, by omega⟩
    obtain ⟨u, hu⟩ : ∃ u, K - (a + t + 1) = a + 1 + u := ⟨K - (a + t + 1) - (a + 1), by omega⟩
    have hKa : K - a = a + 1 + u + t + 1 := by omega
    rw [hKa, hu]
    nlinarith
  intro a ha b hb h
  simp only [coe_range, Set.mem_Iio] at ha hb
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hab | hab
  · exact absurd h (key a b hab hb).ne
  · exact absurd h (key b a hab ha).ne'

/-- `|R_d| ≤ τ(d)` for the Goldbach sieve. -/
lemma abs_rem_le (K z d : ℕ) (hd : d ∣ (goldSieve K z).prodPrimes) :
    |(goldSieve K z).rem d| ≤ #d.divisors := by
  have hP : d ∣ P K z := hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hP (P_pos K z)
  have hcop : Nat.Coprime d K :=
    ((coprime_P K z).coprime_dvd_left hP).coprime_dvd_right (dvd_mul_left K 2)
  have hsq : Squarefree d := (squarefree_P K z).squarefree_of_dvd hP
  have hMK : K / 2 + 1 ≤ K + 1 := by omega
  have hms : (goldSieve K z).multSum d = #{n ∈ range (K / 2 + 1) | d ∣ n * (K - n)} := by
    simp only [multSum, goldSieve]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_image,
      card_image_of_injOn ((injOn K).mono (coe_subset.mpr (filter_subset _ _)))]
  have hrem : (goldSieve K z).rem d =
      ∑ a ∈ d.divisors,
        ((#{n ∈ range (K / 2 + 1) | a ∣ n ∧ d / a ∣ K - n} : ℝ) - (K / 2 + 1 : ℕ) / d) := by
    rw [rem, hms, card_dvd_eq_sum _ K d hMK hd0 hcop, sum_sub_distrib, sum_const, nsmul_eq_mul]
    simp only [goldSieve, tauInv_apply]
    push_cast
    ring
  rw [hrem]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ a ∈ d.divisors,
      |(#{n ∈ range (K / 2 + 1) | a ∣ n ∧ d / a ∣ K - n} : ℝ) - (K / 2 + 1 : ℕ) / d| ≤ 1 := by
    intro a ha
    have had : a ∣ d := Nat.dvd_of_mem_divisors ha
    have hmul : a * (d / a) = d := Nat.mul_div_cancel' had
    have hc : Nat.Coprime a (d / a) :=
      Nat.coprime_of_squarefree_mul (by rw [hmul]; exact hsq)
    have ha0 : 0 < a := Nat.pos_of_dvd_of_pos had hd0
    have hb0 : 0 < d / a := Nat.div_pos (Nat.le_of_dvd hd0 had) ha0
    have h := card_crt (K / 2 + 1) K a (d / a) hMK hc ha0 hb0
    have e : (a : ℝ) * ((d / a : ℕ) : ℝ) = d := by exact_mod_cast hmul
    rwa [e] at h
  refine (sum_le_sum this).trans ?_
  simp

/-- `H n = ∏_{p ∣ n} (1 + 1/p)`. -/
noncomputable def H (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ))

lemma one_le_H (n : ℕ) : 1 ≤ H n :=
  one_le_prod₀ fun p _ => le_add_of_nonneg_right (by positivity)

lemma sum_sqfree_divisors_le (n : ℕ) :
    ∑ a ∈ n.divisors with Squarefree a, (1 : ℝ) / a ≤ H n := by
  rw [H, prod_one_add]
  calc ∑ a ∈ n.divisors with Squarefree a, (1 : ℝ) / a
      = ∑ a ∈ n.divisors with Squarefree a, ∏ p ∈ a.primeFactors, (1 : ℝ) / p := by
        refine sum_congr rfl fun a ha => ?_
        rw [mem_filter] at ha
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree ha.2]
        push_cast
        simp [one_div, prod_inv_distrib]
    _ = ∑ T ∈ {a ∈ n.divisors | Squarefree a}.image Nat.primeFactors,
          ∏ p ∈ T, (1 : ℝ) / p := by
        refine (sum_image (f := fun T : Finset ℕ => ∏ p ∈ T, (1 : ℝ) / p)
          (g := Nat.primeFactors) ?_).symm
        intro a ha b hb h
        simp only [coe_filter, Set.mem_ofPred_eq] at ha hb
        rw [← Nat.prod_primeFactors_of_squarefree ha.2,
          ← Nat.prod_primeFactors_of_squarefree hb.2, h]
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun _ _ _ => by positivity
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hT
        simp only [mem_filter, Nat.mem_divisors] at ha
        exact mem_powerset.mpr (Nat.primeFactors_mono ha.1.1 ha.1.2)

/-- Removing the primes of `n`: `∑_{k ≤ M sqfree} 1/k ≤ H(n) ∑_{k ≤ M sqfree, (k, n) = 1} 1/k`. -/
lemma sum_sqfree_le (n M : ℕ) (hn : n ≠ 0) :
    ∑ k ∈ Icc 1 M with Squarefree k, (1 : ℝ) / k ≤
      H n * ∑ k ∈ Icc 1 M with Squarefree k ∧ Nat.Coprime k n, (1 : ℝ) / k := by
  classical
  set A := {a ∈ n.divisors | Squarefree a}
  set C := {k ∈ Icc 1 M | Squarefree k ∧ Nat.Coprime k n}
  have hsub : {k ∈ Icc 1 M | Squarefree k} ⊆ (A ×ˢ C).image fun x => x.1 * x.2 := by
    intro k hk
    simp only [mem_filter, mem_Icc] at hk
    obtain ⟨⟨hk1, hkM⟩, hsq⟩ := hk
    set g := Nat.gcd k n
    have hgk : g ∣ k := Nat.gcd_dvd_left k n
    have hgn : g ∣ n := Nat.gcd_dvd_right k n
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left n hk1
    rw [mem_image]
    refine ⟨(g, k / g), mem_product.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hgk⟩
    · simp only [A, mem_filter, Nat.mem_divisors]
      exact ⟨⟨hgn, hn⟩, hsq.squarefree_of_dvd hgk⟩
    · simp only [C, mem_filter, mem_Icc]
      refine ⟨⟨Nat.div_pos (Nat.le_of_dvd hk1 hgk) hg0, (Nat.div_le_self k g).trans hkM⟩,
        hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hgk), ?_⟩
      set e := Nat.gcd (k / g) n
      have he1 : e ∣ k / g := Nat.gcd_dvd_left _ _
      have he2 : e ∣ n := Nat.gcd_dvd_right _ _
      have heg : e ∣ g := Nat.dvd_gcd (he1.trans (Nat.div_dvd_of_dvd hgk)) he2
      have hee : e * e ∣ k := by
        rw [← Nat.mul_div_cancel' hgk]; exact mul_dvd_mul heg he1
      exact Nat.isUnit_iff.mp (hsq e hee)
  calc ∑ k ∈ Icc 1 M with Squarefree k, (1 : ℝ) / k
      ≤ ∑ k ∈ (A ×ˢ C).image (fun x => x.1 * x.2), (1 : ℝ) / k :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ x ∈ A ×ˢ C, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) :=
        sum_image_le_of_nonneg fun _ _ => by positivity
    _ = (∑ a ∈ A, (1 : ℝ) / a) * ∑ k ∈ C, (1 : ℝ) / k := by
        rw [sum_mul_sum, sum_product]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        push_cast; rw [one_div_mul_one_div]
    _ ≤ H n * ∑ k ∈ C, (1 : ℝ) / k :=
        mul_le_mul_of_nonneg_right (sum_sqfree_divisors_le n) (sum_nonneg fun _ _ => by positivity)

/-- `log D / (4 H(n)) ≤ ∑_{a ≤ √D sqfree, (a, n) = 1} 1/a`. -/
lemma log_le_sum_coprime {D : ℝ} (hD : 1 ≤ D) (n : ℕ) (hn : n ≠ 0) :
    Real.log D / (4 * H n) ≤
      ∑ a ∈ Icc 1 ⌊Real.sqrt D⌋₊ with Squarefree a ∧ Nat.Coprime a n, (1 : ℝ) / a := by
  set M := ⌊Real.sqrt D⌋₊
  have h1 := BrunTitchmarsh.harmonic_le_two_sqfree M
  have h2 := sum_sqfree_le n M hn
  have hlog := log_add_one_le_harmonic M
  rw [harmonic_eq_sum_Icc] at hlog
  push_cast at hlog
  simp only [← one_div] at hlog
  have hsD : Real.sqrt D < M + 1 := Nat.lt_floor_add_one _
  have hs0 : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by linarith)
  have hlogD : Real.log D = 2 * Real.log (Real.sqrt D) := by
    rw [← Real.log_rpow hs0, Real.rpow_two, Real.sq_sqrt (by linarith)]
  have hl : Real.log (Real.sqrt D) ≤ Real.log (M + 1) := Real.log_le_log hs0 hsD.le
  have hH := one_le_H n
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma tau_le_selbergTerms (K z l : ℕ) (hl : l ∣ (goldSieve K z).prodPrimes) :
    (#l.divisors : ℝ) / l ≤ (goldSieve K z).selbergTerms l := by
  rw [selbergTerms_apply]
  have hν : (goldSieve K z).nu l = (#l.divisors : ℝ) / l := tauInv_apply l
  rw [hν]
  refine le_mul_of_one_le_right (by positivity) ?_
  refine one_le_prod₀ fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpP : p ∣ (goldSieve K z).prodPrimes := (Nat.dvd_of_mem_primeFactors hp).trans hl
  have h0 := (goldSieve K z).nu_pos_of_prime p hp' hpP
  have h1 := (goldSieve K z).nu_lt_one_of_prime p hp' hpP
  rw [one_le_inv₀ (by linarith)]
  linarith

/-- **The main-term bound**: `S(D) ≥ (log D)² / (32 H(2K)²)`. -/
lemma Ssum_ge (K : ℕ) (hK : 0 < K) {D : ℝ} (hD : 1 ≤ D) :
    Real.log D ^ 2 / (32 * H (2 * K) ^ 2) ≤
      SelbergFundamental.Ssum (goldSieve K ⌊D⌋₊) D := by
  classical
  set s := goldSieve K ⌊D⌋₊
  set M := ⌊Real.sqrt D⌋₊
  set A := {k ∈ Icc 1 M | Squarefree k ∧ Nat.Coprime k (2 * K)}
  set Q := {q ∈ A ×ˢ A | Nat.Coprime q.1 q.2}
  have hMs : (M : ℝ) ≤ Real.sqrt D := Nat.floor_le (Real.sqrt_nonneg _)
  have hM2 : (M : ℝ) ^ 2 ≤ D := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg M) hMs 2
    rwa [Real.sq_sqrt (by linarith)] at this
  have hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ M ∧ Squarefree a ∧ Nat.Coprime a (2 * K) := by
    intro a ha
    simp only [A, mem_filter, mem_Icc] at ha
    exact ⟨ha.1.1, ha.1.2, ha.2.1, ha.2.2⟩
  have hsq : (∑ a ∈ A, (1 : ℝ) / a) ^ 2 = ∑ x ∈ A ×ˢ A, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) := by
    rw [sq, sum_mul_sum, sum_product]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    push_cast; rw [one_div_mul_one_div]
  set φ : ℕ × (ℕ × ℕ) → ℕ × ℕ := fun y => (y.1 * y.2.1, y.1 * y.2.2)
  have hsub : A ×ˢ A ⊆ (Icc 1 M ×ˢ Q).image φ := by
    rintro ⟨a, b⟩ hx
    rw [mem_product] at hx
    obtain ⟨ha1, haM, hasq, hacop⟩ := hA a hx.1
    obtain ⟨hb1, hbM, hbsq, hbcop⟩ := hA b hx.2
    have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha1
    have hga : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
    have hgb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
    rw [mem_image]
    refine ⟨(Nat.gcd a b, (a / Nat.gcd a b, b / Nat.gcd a b)), ?_, ?_⟩
    · simp only [Q, A, mem_product, mem_filter, mem_Icc]
      have hgM : Nat.gcd a b ≤ M := (Nat.le_of_dvd ha1 hga).trans haM
      refine ⟨⟨by omega, hgM⟩, ⟨⟨⟨Nat.div_pos (Nat.le_of_dvd ha1 hga) hg0,
        (Nat.div_le_self a _).trans haM⟩, hasq.squarefree_of_dvd (Nat.div_dvd_of_dvd hga),
        hacop.coprime_dvd_left (Nat.div_dvd_of_dvd hga)⟩,
        ⟨⟨Nat.div_pos (Nat.le_of_dvd hb1 hgb) hg0, (Nat.div_le_self b _).trans hbM⟩,
        hbsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hgb),
        hbcop.coprime_dvd_left (Nat.div_dvd_of_dvd hgb)⟩⟩,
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
  have hmaps : ∀ q ∈ Q, q.1 * q.2 ∈ SelbergFundamental.T s D := by
    intro q hq
    simp only [Q, mem_filter, mem_product] at hq
    obtain ⟨ha1, haM, hasq, hacop⟩ := hA q.1 hq.1.1
    obtain ⟨hb1, hbM, hbsq, hbcop⟩ := hA q.2 hq.1.2
    have hle : ((q.1 * q.2 : ℕ) : ℝ) ≤ D := by
      have : q.1 * q.2 ≤ M * M := Nat.mul_le_mul haM hbM
      have h' : ((q.1 * q.2 : ℕ) : ℝ) ≤ (M : ℝ) * M := by exact_mod_cast this
      nlinarith
    simp only [SelbergFundamental.T, mem_filter, Nat.mem_divisors]
    refine ⟨⟨?_, (P_pos _ _).ne'⟩, hle⟩
    exact dvd_P (Nat.squarefree_mul_iff.mpr ⟨hq.2, hasq, hbsq⟩)
      (Nat.coprime_mul_iff_left.mpr ⟨hacop, hbcop⟩)
      (Nat.le_floor hle)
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
    sum_le_sum fun l hl => tau_le_selbergTerms K _ l (SelbergFundamental.mem_T_dvd s hl)
  have hlow := log_le_sum_coprime hD (2 * K) (by omega)
  have hH := one_le_H (2 * K)
  have hlog0 : 0 ≤ Real.log D := Real.log_nonneg hD
  have hsq' : (Real.log D / (4 * H (2 * K))) ^ 2 ≤ (∑ a ∈ A, (1 : ℝ) / a) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlow 2
  have e : (Real.log D / (4 * H (2 * K))) ^ 2 = Real.log D ^ 2 / (16 * H (2 * K) ^ 2) := by
    field_simp; ring
  rw [e] at hsq'
  have e2 : Real.log D ^ 2 / (32 * H (2 * K) ^ 2) =
      Real.log D ^ 2 / (16 * H (2 * K) ^ 2) / 2 := by field_simp; ring
  rw [e2]
  linarith

/-- Goldbach representations `K = p + q` with `p ≤ q`, counted by `p ≤ K / 2`. -/
def G (K : ℕ) : ℕ := #{p ∈ range (K / 2 + 1) | p.Prime ∧ (K - p).Prime}

/-- **Goldbach representations via the Selberg sieve** (explicit form): for every `D > 1`,
`G(K) ≤ D + 32 H(2K)² (K/2 + 1) / (log D)² + 8 D⁵`. -/
theorem G_le (K : ℕ) (hK : 0 < K) {D : ℝ} (hD : 1 < D) :
    (G K : ℝ) ≤ D + 32 * H (2 * K) ^ 2 * (K / 2 + 1 : ℕ) / Real.log D ^ 2 + 8 * D ^ 5 := by
  set z := ⌊D⌋₊
  set s := goldSieve K z
  set R := {p ∈ range (K / 2 + 1) | p.Prime ∧ (K - p).Prime}
  have hD0 : (0 : ℝ) ≤ D := by linarith
  have hsplit := card_filter_add_card_filter_not (s := R) (fun p => p ≤ z)
  have hsmall : #{p ∈ R | p ≤ z} ≤ z := by
    calc _ ≤ #(Icc 1 z) := by
          refine card_le_card fun p hp => ?_
          simp only [R, mem_filter] at hp
          rw [mem_Icc]; exact ⟨hp.1.2.1.one_lt.le, hp.2⟩
      _ = z := by simp
  have hbig : #{p ∈ R | ¬ p ≤ z} ≤
      #{n ∈ range (K / 2 + 1) | Nat.Coprime (P K z) (n * (K - n))} := by
    refine card_le_card fun p hp => ?_
    simp only [R, mem_filter, mem_range] at hp ⊢
    refine ⟨hp.1.1, Nat.Coprime.mul_right ?_ ?_⟩
    · exact (BrunTitchmarsh.coprime_of_prime_gt hp.1.2.1 (not_le.mp hp.2)).coprime_dvd_left
        (P_dvd K z)
    · exact (BrunTitchmarsh.coprime_of_prime_gt hp.1.2.2 (by omega)).coprime_dvd_left
        (P_dvd K z)
  have hsift : s.siftedSum =
      #{n ∈ range (K / 2 + 1) | Nat.Coprime (P K z) (n * (K - n))} := by
    simp only [siftedSum, s, goldSieve]
    rw [sum_image fun x hx y hy h => injOn K (mem_coe.mpr hx) (mem_coe.mpr hy) h, sum_boole]
  have hfund := SelbergFundamental.siftedSum_le s hD.le
  have hS := Ssum_ge K hK hD.le
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hH := one_le_H (2 * K)
  have hmain : s.totalMass / SelbergFundamental.Ssum s D ≤
      32 * H (2 * K) ^ 2 * (K / 2 + 1 : ℕ) / Real.log D ^ 2 := by
    have hN : (0 : ℝ) ≤ (K / 2 + 1 : ℕ) := Nat.cast_nonneg _
    have hmass : s.totalMass = (K / 2 + 1 : ℕ) := rfl
    have hl2 : 0 < Real.log D ^ 2 := by positivity
    have hS0 : 0 < Real.log D ^ 2 / (32 * H (2 * K) ^ 2) := by positivity
    rw [hmass, div_le_div_iff₀ (by linarith) hl2]
    have := mul_le_mul_of_nonneg_left hS hN
    calc ((K / 2 + 1 : ℕ) : ℝ) * Real.log D ^ 2
        = ((K / 2 + 1 : ℕ) : ℝ) * (Real.log D ^ 2 / (32 * H (2 * K) ^ 2)) *
            (32 * H (2 * K) ^ 2) := by field_simp
      _ ≤ ((K / 2 + 1 : ℕ) : ℝ) * SelbergFundamental.Ssum s D * (32 * H (2 * K) ^ 2) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  have herr : ∑ d ∈ Nat.divisors s.prodPrimes with ((d : ℕ) : ℝ) ≤ D ^ 2,
      (#(Nat.divisors d) : ℝ) ^ 2 * |s.rem d| ≤ 8 * D ^ 5 := by
    set L := ⌊D ^ 2⌋₊
    have hcard : (#{d ∈ Nat.divisors s.prodPrimes | ((d : ℕ) : ℝ) ≤ D ^ 2} : ℝ) ≤ D ^ 2 := by
      have h1 : #{d ∈ Nat.divisors s.prodPrimes | ((d : ℕ) : ℝ) ≤ D ^ 2} ≤ L := by
        calc _ ≤ #(Icc 1 L) := by
              refine card_le_card fun d hd => ?_
              simp only [mem_filter, Nat.mem_divisors] at hd
              rw [mem_Icc]
              exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hd.1.2),
                Nat.le_floor hd.2⟩
          _ = L := by simp
      calc _ ≤ (L : ℝ) := by exact_mod_cast h1
        _ ≤ D ^ 2 := Nat.floor_le (by positivity)
    calc ∑ d ∈ Nat.divisors s.prodPrimes with ((d : ℕ) : ℝ) ≤ D ^ 2,
          (#(Nat.divisors d) : ℝ) ^ 2 * |s.rem d|
        ≤ ∑ d ∈ Nat.divisors s.prodPrimes with ((d : ℕ) : ℝ) ≤ D ^ 2, 8 * D ^ 3 := by
          refine sum_le_sum fun d hd => ?_
          rw [mem_filter] at hd
          have h1 := abs_rem_le K z d (Nat.dvd_of_mem_divisors hd.1)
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
  have htot : (G K : ℝ) ≤ z + s.siftedSum := by
    rw [hsift]
    have : G K ≤ z + #{n ∈ range (K / 2 + 1) | Nat.Coprime (P K z) (n * (K - n))} := by
      have hG : G K = #R := rfl
      omega
    exact_mod_cast this
  linarith

/-- **Goldbach representations are `O(H(2K)² K / log² K)`**: for `K ≥ 2`,
`G(K) ≤ 3200 H(2K)² K / (log K)² + 9 √K`. -/
theorem G_le_log_sq (K : ℕ) (hK : 2 ≤ K) :
    (G K : ℝ) ≤ 3200 * H (2 * K) ^ 2 * K / Real.log K ^ 2 + 9 * Real.sqrt K := by
  have hK1 : (1 : ℝ) < K := by exact_mod_cast hK
  have hK0 : (0 : ℝ) < K := by linarith
  set D := (K : ℝ) ^ ((1 : ℝ) / 10)
  have hD : 1 < D := Real.one_lt_rpow hK1 (by norm_num)
  have h := G_le K (by omega) hD
  have hlog : Real.log D = Real.log K / 10 := by
    rw [Real.log_rpow hK0]; ring
  have hD5 : D ^ 5 = Real.sqrt K := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hK0.le]; norm_num
  have hDle : D ≤ Real.sqrt K := by
    rw [← hD5]
    have : (1 : ℝ) ≤ D := hD.le
    nlinarith [pow_le_pow_right₀ this (by norm_num : 1 ≤ 5)]
  rw [hlog, hD5] at h
  have hM : ((K / 2 + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : K / 2 + 1 ≤ K)
  have hlK : 0 < Real.log K := Real.log_pos hK1
  have hH := one_le_H (2 * K)
  have e : 32 * H (2 * K) ^ 2 * ((K / 2 + 1 : ℕ) : ℝ) / (Real.log K / 10) ^ 2 ≤
      3200 * H (2 * K) ^ 2 * K / Real.log K ^ 2 := by
    rw [div_pow, div_div_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    have := mul_le_mul_of_nonneg_left hM (show 0 ≤ 3200 * H (2 * K) ^ 2 by positivity)
    nlinarith
  linarith

end GoldbachSieve
