/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.TwinPrimeSieve

/-!
# The Brun–Titchmarsh inequality in arithmetic progressions

For `q ≥ 1`, any residue `a` and every `D > 1`,

`#{p ∈ (x, x + y] prime | p ≡ a (mod q)} ≤ D + 2y / (φ(q) log D) + 8 D⁴`,

and with `D = (y/q)^{1/5}`, for `y > q`,

`π(x + y; q, a) - π(x; q, a) ≤ 10 y / (φ(q) log(y/q)) + 9 (y/q)^{4/5}`,

the classical shape `≪ y / (φ(q) log(y/q))`, uniform in `x` and `a`.

## Proof

Sift the progression `{n ∈ (x, x + y] | n ≡ a (mod q)}` (total mass `X = y/q`) by the primes
`≤ z = ⌊D⌋` not dividing `q`, with `ν(d) = 1/d`. For `d` coprime to `q` the conditions
`n ≡ a (mod q)`, `d ∣ n` are one class modulo `qd` (Chinese remainder theorem), so `|R_d| ≤ 2`.

The factor `1/φ(q)` comes from the main term: every squarefree `l ≤ z` factors as `l = d m` with
`d = (l, q)` and `(m, q) = 1`, so
`∑_{l ≤ z squarefree} 1/l ≤ (∑_{d ∣ q squarefree} 1/d) ∑_{m ≤ z squarefree, (m,q)=1} 1/m`, and
`∑_{d ∣ q squarefree} 1/d = ∏_{p ∣ q} (1 + 1/p) ≤ q/φ(q)`. Hence
`S(D) ≥ (φ(q)/q) (log D)/2` and `X / S(D) ≤ 2y / (φ(q) log D)`.

## Main results

* `BrunTitchmarshAP.sum_sqfree_divisors_le`: `∑_{d ∣ q squarefree} 1/d ≤ q/φ(q)`.
* `BrunTitchmarshAP.Ssum_ge`: `S(D) ≥ (φ(q)/q) (log D)/2`.
* `BrunTitchmarshAP.card_primes_le`, `BrunTitchmarshAP.card_primes_le_rpow`.
-/

open Finset ArithmeticFunction BoundingSieve
open scoped ArithmeticFunction.Moebius

namespace BrunTitchmarshAP

/-- The product of the primes `≤ z` not dividing `q`. -/
def coprimePrimorial (z q : ℕ) : ℕ := ∏ p ∈ {p ∈ range (z + 1) | p.Prime ∧ ¬ p ∣ q}, p

lemma coprimePrimorial_dvd (z q : ℕ) : coprimePrimorial z q ∣ primorial z := by
  refine prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  simp only [mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

lemma squarefree_coprimePrimorial (z q : ℕ) : Squarefree (coprimePrimorial z q) :=
  (squarefree_primorial z).squarefree_of_dvd (coprimePrimorial_dvd z q)

lemma coprimePrimorial_pos (z q : ℕ) : 0 < coprimePrimorial z q :=
  Nat.pos_of_dvd_of_pos (coprimePrimorial_dvd z q) (primorial_pos z)

lemma coprime_coprimePrimorial (z q : ℕ) : Nat.Coprime (coprimePrimorial z q) q := by
  rw [coprimePrimorial, Nat.coprime_prod_left_iff]
  intro p hp
  rw [mem_filter] at hp
  exact (Nat.Prime.coprime_iff_not_dvd hp.2.1).mpr hp.2.2

lemma dvd_coprimePrimorial {l z q : ℕ} (hl : Squarefree l) (hlq : Nat.Coprime l q)
    (hlz : l ≤ z) : l ∣ coprimePrimorial z q := by
  rw [← Nat.prod_primeFactors_of_squarefree hl, coprimePrimorial]
  refine prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  rw [mem_filter, mem_range]
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpl := Nat.le_of_mem_primeFactors hp
  refine ⟨by omega, hp', fun hpq => hp'.ne_one ?_⟩
  exact Nat.eq_one_of_dvd_one (hlq ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hpq)

/-- Numbers `≡ c (mod r)` in `(x, x + y]`: `y / r + θ`, `|θ| ≤ 2`. -/
lemma abs_card_Ioc_modEq_sub_le (x y r c : ℕ) (hr : 0 < r) :
    |(#{n ∈ Ioc x (x + y) | n ≡ c [MOD r]} : ℝ) - y / r| ≤ 2 := by
  have e : {n ∈ Ioc x (x + y) | n ≡ c [MOD r]} =
      {n ∈ range (x + y + 1) | n ≡ c [MOD r]} \ {n ∈ range (x + 1) | n ≡ c [MOD r]} := by
    ext n; simp only [mem_filter, mem_Ioc, mem_range, mem_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h3⟩, fun h => by omega⟩
    · rintro ⟨⟨h1, h3⟩, h4⟩
      refine ⟨⟨?_, by omega⟩, h3⟩
      by_contra hc; exact h4 ⟨by omega, h3⟩
  have hsub : {n ∈ range (x + 1) | n ≡ c [MOD r]} ⊆ {n ∈ range (x + y + 1) | n ≡ c [MOD r]} := by
    intro n; simp only [mem_filter, mem_range]; rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  rw [e, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  have h1 := TwinPrimeSieve.abs_card_modEq_sub_le (x + y + 1) r c hr
  have h2 := TwinPrimeSieve.abs_card_modEq_sub_le (x + 1) r c hr
  have e2 : ((x + y + 1 : ℕ) : ℝ) / r - ((x + 1 : ℕ) : ℝ) / r = y / r := by push_cast; ring
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The sieve problem: the progression `n ≡ a (mod q)` in `(x, x + y]`, sifted by the primes
`≤ z` not dividing `q`. -/
noncomputable def apSieve (x y q a z : ℕ) : BoundingSieve where
  support := {n ∈ Ioc x (x + y) | n ≡ a [MOD q]}
  prodPrimes := coprimePrimorial z q
  prodPrimes_squarefree := squarefree_coprimePrimorial z q
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := y / q
  nu := BrunTitchmarsh.invId
  nu_mult := BrunTitchmarsh.invId_mult
  nu_pos_of_prime := fun p hp _ => by
    rw [BrunTitchmarsh.invId_apply]; exact inv_pos.mpr (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp _ => by
    rw [BrunTitchmarsh.invId_apply]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

lemma abs_rem_le (x y q a z d : ℕ) (hq : 0 < q) (hd : d ∣ (apSieve x y q a z).prodPrimes) :
    |(apSieve x y q a z).rem d| ≤ 2 := by
  have hdP : d ∣ coprimePrimorial z q := hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdP (coprimePrimorial_pos z q)
  have hcop : Nat.Coprime q d :=
    ((coprime_coprimePrimorial z q).coprime_dvd_left hdP).symm
  obtain ⟨c, hca, hcd⟩ := Nat.chineseRemainder hcop a 0
  have e : {n ∈ {n ∈ Ioc x (x + y) | n ≡ a [MOD q]} | d ∣ n} =
      {n ∈ Ioc x (x + y) | n ≡ c [MOD q * d]} := by
    rw [filter_filter]
    refine filter_congr fun n _ => ?_
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop, ← Nat.modEq_zero_iff_dvd]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.trans hca.symm, h2.trans hcd.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.trans hca, h2.trans hcd⟩
  have hms : (apSieve x y q a z).multSum d = #{n ∈ Ioc x (x + y) | n ≡ c [MOD q * d]} := by
    simp only [multSum, apSieve]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, e]
  have h := abs_card_Ioc_modEq_sub_le x y (q * d) c (Nat.mul_pos hq hd0)
  rw [rem, hms]
  simp only [apSieve, BrunTitchmarsh.invId_apply]
  have e2 : (d : ℝ)⁻¹ * (y / q) = y / ((q * d : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [e2]; exact h

/-- `∑_{d ∣ q, d squarefree} 1/d ≤ q / φ(q)`. -/
lemma sum_sqfree_divisors_le (q : ℕ) (hq : 0 < q) :
    ∑ d ∈ q.divisors with Squarefree d, (1 : ℝ) / d ≤ q / q.totient := by
  classical
  set P := q.primeFactors
  have hsub : {d ∈ q.divisors | Squarefree d} ⊆ P.powerset.image fun t => ∏ p ∈ t, p := by
    intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd
    rw [mem_image]
    exact ⟨d.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono hd.1.1 hd.1.2),
      Nat.prod_primeFactors_of_squarefree hd.2⟩
  have h1 : ∑ d ∈ q.divisors with Squarefree d, (1 : ℝ) / d ≤ ∏ p ∈ P, (1 + 1 / (p : ℝ)) := by
    calc _ ≤ ∑ d ∈ P.powerset.image (fun t => ∏ p ∈ t, p), (1 : ℝ) / d :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ t ∈ P.powerset, (1 : ℝ) / ((∏ p ∈ t, p : ℕ) : ℝ) :=
          sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = ∏ p ∈ P, (1 + 1 / (p : ℝ)) := by
          rw [prod_one_add]
          refine sum_congr rfl fun t _ => ?_
          push_cast
          rw [one_div, ← prod_inv_distrib]
          simp only [one_div]
  have hφ : (q.totient : ℝ) * ∏ p ∈ P, (p : ℝ) = q * ∏ p ∈ P, ((p : ℝ) - 1) := by
    have h := Nat.totient_mul_prod_primeFactors q
    have h' : ((q.totient * ∏ p ∈ P, p : ℕ) : ℝ) = ((q * ∏ p ∈ P, (p - 1) : ℕ) : ℝ) := by
      rw [h]
    push_cast at h'
    rw [h']
    congr 1
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le]; simp
  have hφ0 : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hprod : ∏ p ∈ P, (1 + 1 / (p : ℝ)) ≤ ∏ p ∈ P, ((p : ℝ) / ((p : ℝ) - 1)) := by
    refine prod_le_prod₀ (fun p _ => by positivity) fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [le_div_iff₀ (by linarith)]
    field_simp
    nlinarith
  have hq' : ∏ p ∈ P, ((p : ℝ) / ((p : ℝ) - 1)) = q / q.totient := by
    rw [prod_div_distrib, div_eq_div_iff _ hφ0.ne']
    · rw [mul_comm, hφ, mul_comm]
    · refine (prod_pos fun p hp => ?_).ne'
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      linarith
  linarith

/-- `S(D) ≥ (φ(q)/q) · (log D)/2`. -/
lemma Ssum_ge (x y q a : ℕ) (hq : 0 < q) {D : ℝ} (hD : 1 ≤ D) :
    (q.totient : ℝ) / q * (Real.log D / 2) ≤
      SelbergFundamental.Ssum (apSieve x y q a ⌊D⌋₊) D := by
  classical
  set s := apSieve x y q a ⌊D⌋₊
  set M := ⌊D⌋₊
  set A := {m ∈ Icc 1 M | Squarefree m ∧ Nat.Coprime m q}
  set B := {d ∈ q.divisors | Squarefree d}
  have hM1 : 1 ≤ M := Nat.one_le_floor_iff _ |>.mpr hD
  -- `g(l) ≥ 1/l`
  have hg : ∀ l ∈ SelbergFundamental.T s D, (1 : ℝ) / l ≤ s.selbergTerms l := by
    intro l _
    rw [selbergTerms_apply]
    have hν : s.nu l = (l : ℝ)⁻¹ := BrunTitchmarsh.invId_apply l
    rw [hν, one_div]
    refine le_mul_of_one_le_right (by positivity) ?_
    refine one_le_prod₀ fun p hp => ?_
    have hp' := Nat.prime_of_mem_primeFactors hp
    have h1 : s.nu p = (p : ℝ)⁻¹ := BrunTitchmarsh.invId_apply p
    rw [h1]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    have hpos : 0 < 1 - (p : ℝ)⁻¹ := by
      rw [sub_pos]; exact inv_lt_one_of_one_lt₀ hp1
    rw [one_le_inv₀ hpos]
    have : 0 < (p : ℝ)⁻¹ := by positivity
    linarith
  have hAT : A ⊆ SelbergFundamental.T s D := by
    intro k hk
    simp only [A, mem_filter, mem_Icc] at hk
    simp only [SelbergFundamental.T, mem_filter, Nat.mem_divisors]
    refine ⟨⟨dvd_coprimePrimorial hk.2.1 hk.2.2 hk.1.2, (coprimePrimorial_pos _ _).ne'⟩, ?_⟩
    exact (Nat.cast_le.mpr hk.1.2).trans (Nat.floor_le (by linarith))
  -- every squarefree `l ≤ M` is `d m` with `d ∣ q` and `(m, q) = 1`
  have hsub : {l ∈ Icc 1 M | Squarefree l} ⊆ (B ×ˢ A).image fun x : ℕ × ℕ => x.1 * x.2 := by
    intro l hl
    rw [mem_filter, mem_Icc] at hl
    obtain ⟨⟨hl1, hlM⟩, hsq⟩ := hl
    set d := Nat.gcd l q
    have hd0 : 0 < d := Nat.gcd_pos_of_pos_left q hl1
    have hdl : d ∣ l := Nat.gcd_dvd_left l q
    have hml : l / d ∣ l := Nat.div_dvd_of_dvd hdl
    rw [mem_image]
    refine ⟨(d, l / d), ?_, Nat.mul_div_cancel' hdl⟩
    simp only [B, A, mem_product, mem_filter, Nat.mem_divisors, mem_Icc]
    refine ⟨⟨⟨Nat.gcd_dvd_right l q, hq.ne'⟩, hsq.squarefree_of_dvd hdl⟩,
      ⟨⟨Nat.div_pos (Nat.le_of_dvd hl1 hdl) hd0, (Nat.div_le_self l d).trans hlM⟩,
        hsq.squarefree_of_dvd hml, ?_⟩⟩
    refine Nat.coprime_of_dvd fun k hk hkm hkq => ?_
    have hkl : k ∣ l := hkm.trans hml
    have hkd : k ∣ d := Nat.dvd_gcd hkl hkq
    have hkk : k * k ∣ l := by
      rw [← Nat.mul_div_cancel' hdl]; exact mul_dvd_mul hkd hkm
    exact hk.ne_one (Nat.isUnit_iff.mp (hsq k hkk))
  have hprod : ∑ l ∈ Icc 1 M with Squarefree l, (1 : ℝ) / l ≤
      (q : ℝ) / q.totient * ∑ m ∈ A, (1 : ℝ) / m := by
    calc ∑ l ∈ Icc 1 M with Squarefree l, (1 : ℝ) / l
        ≤ ∑ l ∈ (B ×ˢ A).image (fun x : ℕ × ℕ => x.1 * x.2), (1 : ℝ) / l :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ x ∈ B ×ˢ A, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) :=
          sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = (∑ d ∈ B, (1 : ℝ) / d) * ∑ m ∈ A, (1 : ℝ) / m := by
          rw [sum_mul_sum, sum_product]
          refine sum_congr rfl fun d _ => sum_congr rfl fun m _ => ?_
          push_cast; rw [one_div_mul_one_div]
      _ ≤ (q : ℝ) / q.totient * ∑ m ∈ A, (1 : ℝ) / m :=
          mul_le_mul_of_nonneg_right (sum_sqfree_divisors_le q hq)
            (sum_nonneg fun _ _ => by positivity)
  have hH := BrunTitchmarsh.harmonic_le_two_sqfree M
  have hlog := log_add_one_le_harmonic M
  rw [harmonic_eq_sum_Icc] at hlog
  push_cast at hlog
  simp only [← one_div] at hlog
  have hDM : D < M + 1 := Nat.lt_floor_add_one D
  have hlogD : Real.log D ≤ Real.log (M + 1) := Real.log_le_log (by linarith) hDM.le
  have hφ0 : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hA : (q.totient : ℝ) / q * (Real.log D / 2) ≤ ∑ m ∈ A, (1 : ℝ) / m := by
    have h1 : Real.log D / 2 ≤ (q : ℝ) / q.totient * ∑ m ∈ A, (1 : ℝ) / m := by linarith
    calc (q.totient : ℝ) / q * (Real.log D / 2)
        ≤ (q.totient : ℝ) / q * ((q : ℝ) / q.totient * ∑ m ∈ A, (1 : ℝ) / m) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ∑ m ∈ A, (1 : ℝ) / m := by field_simp
  calc (q.totient : ℝ) / q * (Real.log D / 2) ≤ ∑ m ∈ A, (1 : ℝ) / m := hA
    _ ≤ ∑ l ∈ SelbergFundamental.T s D, (1 : ℝ) / l :=
        sum_le_sum_of_subset_of_nonneg hAT (fun _ _ _ => by positivity)
    _ ≤ SelbergFundamental.Ssum s D := sum_le_sum hg

/-- **Brun–Titchmarsh inequality in arithmetic progressions** (Selberg sieve, explicit form):
for `q ≥ 1` and every `D > 1`, the number of primes `p ≡ a (mod q)` in `(x, x + y]` is at most
`D + 2y / (φ(q) log D) + 8 D⁴`. -/
theorem card_primes_le (x y q a : ℕ) (hq : 0 < q) {D : ℝ} (hD : 1 < D) :
    (#{p ∈ Ioc x (x + y) | p.Prime ∧ p ≡ a [MOD q]} : ℝ) ≤
      D + 2 * y / (q.totient * Real.log D) + 8 * D ^ 4 := by
  set z := ⌊D⌋₊
  set s := apSieve x y q a z
  have hD0 : (0 : ℝ) ≤ D := by linarith
  have hsplit := card_filter_add_card_filter_not
    (s := {p ∈ Ioc x (x + y) | p.Prime ∧ p ≡ a [MOD q]}) (fun p => p ≤ z)
  have hsmall : #{p ∈ {p ∈ Ioc x (x + y) | p.Prime ∧ p ≡ a [MOD q]} | p ≤ z} ≤ z := by
    calc _ ≤ #(Icc 1 z) := by
          refine card_le_card fun p hp => ?_
          simp only [mem_filter] at hp
          rw [mem_Icc]; exact ⟨hp.1.2.1.one_lt.le, hp.2⟩
      _ = z := by simp
  have hbig : #{p ∈ {p ∈ Ioc x (x + y) | p.Prime ∧ p ≡ a [MOD q]} | ¬ p ≤ z} ≤
      #{n ∈ {n ∈ Ioc x (x + y) | n ≡ a [MOD q]} | Nat.Coprime (coprimePrimorial z q) n} := by
    refine card_le_card fun p hp => ?_
    simp only [mem_filter] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.2⟩, (BrunTitchmarsh.coprime_of_prime_gt hp.1.2.1
      (not_le.mp hp.2)).coprime_dvd_left (coprimePrimorial_dvd z q)⟩
  have hsift : s.siftedSum =
      #{n ∈ {n ∈ Ioc x (x + y) | n ≡ a [MOD q]} | Nat.Coprime (coprimePrimorial z q) n} := by
    simp only [siftedSum, s, apSieve]
    rw [sum_boole]
  have hfund := SelbergFundamental.siftedSum_le s hD.le
  have hS := Ssum_ge x y q a hq hD.le
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hφ0 : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hmain : s.totalMass / SelbergFundamental.Ssum s D ≤
      2 * y / (q.totient * Real.log D) := by
    have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    have hmass : s.totalMass = y / q := rfl
    have hpos : 0 < (q.totient : ℝ) / q * (Real.log D / 2) := by positivity
    rw [hmass]
    calc (y : ℝ) / q / SelbergFundamental.Ssum s D
        ≤ (y : ℝ) / q / ((q.totient : ℝ) / q * (Real.log D / 2)) :=
          div_le_div_of_nonneg_left (by positivity) hpos hS
      _ = 2 * y / (q.totient * Real.log D) := by field_simp
  have herr : ∑ d ∈ Nat.divisors s.prodPrimes with ((d : ℕ) : ℝ) ≤ D ^ 2,
      (#(Nat.divisors d) : ℝ) ^ 2 * |s.rem d| ≤ 8 * D ^ 4 := by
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
        ≤ ∑ d ∈ Nat.divisors s.prodPrimes with ((d : ℕ) : ℝ) ≤ D ^ 2, 8 * D ^ 2 := by
          refine sum_le_sum fun d hd => ?_
          rw [mem_filter] at hd
          have h1 := abs_rem_le x y q a z d hq (Nat.dvd_of_mem_divisors hd.1)
          have h2 := BrunTitchmarsh.card_divisors_sq_le d
          calc (#(Nat.divisors d) : ℝ) ^ 2 * |s.rem d| ≤ 4 * d * 2 :=
                mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
            _ ≤ 8 * D ^ 2 := by linarith [hd.2]
      _ = (#{d ∈ Nat.divisors s.prodPrimes | ((d : ℕ) : ℝ) ≤ D ^ 2} : ℝ) * (8 * D ^ 2) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ D ^ 2 * (8 * D ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 8 * D ^ 4 := by ring
  have hz : (z : ℝ) ≤ D := Nat.floor_le hD0
  have htot : (#{p ∈ Ioc x (x + y) | p.Prime ∧ p ≡ a [MOD q]} : ℝ) ≤ z + s.siftedSum := by
    rw [hsift]
    have : #{p ∈ Ioc x (x + y) | p.Prime ∧ p ≡ a [MOD q]} ≤
        z + #{n ∈ {n ∈ Ioc x (x + y) | n ≡ a [MOD q]} |
          Nat.Coprime (coprimePrimorial z q) n} := by
      omega
    exact_mod_cast this
  linarith

/-- **Brun–Titchmarsh in progressions**: for `y > q`,
`π(x + y; q, a) - π(x; q, a) ≤ 10 y / (φ(q) log(y/q)) + 9 (y/q)^{4/5}`. -/
theorem card_primes_le_rpow (x y q a : ℕ) (hq : 0 < q) (hyq : q < y) :
    (#{p ∈ Ioc x (x + y) | p.Prime ∧ p ≡ a [MOD q]} : ℝ) ≤
      10 * y / (q.totient * Real.log ((y : ℝ) / q)) + 9 * ((y : ℝ) / q) ^ ((4 : ℝ) / 5) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hyq' : (1 : ℝ) < (y : ℝ) / q := by
    rw [one_lt_div hq0]; exact_mod_cast hyq
  have hY0 : (0 : ℝ) < (y : ℝ) / q := by linarith
  set Y := (y : ℝ) / q
  set D := Y ^ ((1 : ℝ) / 5)
  have hD : 1 < D := Real.one_lt_rpow hyq' (by norm_num)
  have h := card_primes_le x y q a hq hD
  have hlog : Real.log D = Real.log Y / 5 := by
    rw [Real.log_rpow hY0]; ring
  have hD4 : D ^ 4 = Y ^ ((4 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
  have hDle : D ≤ Y ^ ((4 : ℝ) / 5) := by
    rw [← hD4]
    have : (1 : ℝ) ≤ D := hD.le
    nlinarith [pow_le_pow_right₀ this (by norm_num : 1 ≤ 4)]
  rw [hlog, hD4] at h
  have e : 2 * (y : ℝ) / (q.totient * (Real.log Y / 5)) =
      10 * y / (q.totient * Real.log Y) := by
    field_simp; ring
  rw [e] at h
  linarith

end BrunTitchmarshAP
