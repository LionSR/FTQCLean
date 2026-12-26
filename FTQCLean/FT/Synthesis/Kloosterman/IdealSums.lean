/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Kloosterman.ConicFourier
import FTQCLean.FT.Synthesis.Kloosterman.LValue
import FTQCLean.ForMathlib.NumberTheory.DivisorBound
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius

/-!
# Sums over the ideals of `ℤ[√2]` for the circle method

The local densities and divisor bounds of the circle method for the norm equation (Gottesman,
Theorem 15.2 (i); see `docs/paper-gaps/thm15_2_clause_i.tex`):

* `conicCard_eq_mul_sum`: `ρ_c(𝔡) = N𝔡 ∑_{𝔢 ∣ 𝔡} μ(𝔢) χ(𝔢) / N𝔢` for `𝔡` of odd norm coprime
  to `c`, with the Möbius function of the ideals; hence `ρ_c(𝔡) ≤ τ(𝔡) N𝔡`, and
  `N𝔡 ≤ τ(𝔡) ρ_c(𝔡)` (`absNorm_le_mul_conicCard`);
* `sum_idealsLE_chi_mul_conicCard_ge`: the singular series
  `∑_{N𝔡 ≤ Y} χ(𝔡) ρ_c(𝔡) / N𝔡² ≥ 7/32 - 20 (1 + log Y)² / √Y`;
* `card_divisors_le_sq`, `sqDivisorSum_le`: `τ(𝔡) ≤ τ(N𝔡)²` and `σ'(𝔣) ≤ τ(N𝔣) σ'(N𝔣)`;
* `sub_card_filter_le_divisorSum`: the hyperbola bound
  `I(𝔫) ≥ 2 ∑_{𝔡 ∣ 𝔫, N𝔡 ≤ Y} χ(𝔡) - #{𝔡 ∣ 𝔫 : Y₋ ≤ N𝔡 ≤ Y₊}` when `χ(𝔫) = 1` and
  `Y Y₋ ≤ N𝔫 ≤ Y Y₊`.
-/

namespace CliffordTExact.NormSum

open Ideal Finset Zsqrtd

variable {𝔡 𝔢 𝔣 𝔞 𝔟 𝔭 𝔫 : Ideal (ℤ√2)} {c : ℤ√2}

/-! ### Reindexing -/

/-- Pairs `(𝔡, (𝔢, 𝔣))` with `𝔢 𝔣 = 𝔡` and `N𝔡 ≤ X` are the pairs `(𝔢, 𝔣)` with
`N𝔣 ≤ X / N𝔢`. -/
theorem sum_idealsLE_sum_divisorsAntidiagonal {M : Type*} [AddCommMonoid M] (X : ℕ)
    (F : Ideal (ℤ√2) × Ideal (ℤ√2) → M) :
    ∑ 𝔡 ∈ idealsLE X, ∑ p ∈ divisorsAntidiagonal 𝔡, F p =
      ∑ 𝔢 ∈ idealsLE X, ∑ 𝔣 ∈ idealsLE (X / absNorm 𝔢), F (𝔢, 𝔣) := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨x.2.1, x.2.2⟩) (fun x => ⟨x.1 * x.2, (x.1, x.2)⟩) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · rintro ⟨𝔡, p⟩ h
    rw [mem_sigma, mem_idealsLE, mem_divisorsAntidiagonal] at h
    obtain ⟨⟨h0, hX⟩, hp, -⟩ := h
    rw [← hp] at h0 hX
    have h1 : p.1 ≠ ⊥ := left_ne_zero_of_mul h0
    have h2 : p.2 ≠ ⊥ := right_ne_zero_of_mul h0
    have hp1 := absNorm_pos h1
    have hp2 := absNorm_pos h2
    rw [map_mul] at hX
    rw [mem_sigma, mem_idealsLE, mem_idealsLE, Nat.le_div_iff_mul_le hp1]
    exact ⟨⟨h1, le_trans (Nat.le_mul_of_pos_right _ hp2) hX⟩, h2, by rw [mul_comm]; exact hX⟩
  · rintro ⟨𝔢, 𝔣⟩ h
    rw [mem_sigma, mem_idealsLE, mem_idealsLE] at h
    obtain ⟨⟨h1, -⟩, h2, hX⟩ := h
    rw [Nat.le_div_iff_mul_le (absNorm_pos h1)] at hX
    dsimp only
    refine mem_sigma.2 ⟨mem_idealsLE.2 ⟨mul_ne_zero h1 h2, ?_⟩,
      mem_divisorsAntidiagonal.2 ⟨rfl, mul_ne_zero h1 h2⟩⟩
    rw [map_mul, mul_comm]
    exact hX
  · rintro ⟨𝔡, p⟩ h
    rw [mem_sigma, mem_divisorsAntidiagonal] at h
    obtain ⟨-, hp, -⟩ := h
    dsimp only at hp ⊢
    subst hp
    rfl
  · rintro ⟨𝔢, 𝔣⟩ _
    rfl

theorem mem_idealsLE_of_mem_divisors {X : ℕ} (h𝔡 : 𝔡 ∈ idealsLE X) (h𝔣 : 𝔣 ∈ divisors 𝔡) :
    𝔣 ∈ idealsLE X := by
  rw [mem_idealsLE] at h𝔡 ⊢
  rw [mem_divisors_of_ne_bot h𝔡.1, dvd_iff_le] at h𝔣
  refine ⟨fun h => h𝔡.1 (le_bot_iff.1 (h ▸ h𝔣)), ?_⟩
  exact (Nat.le_of_dvd (absNorm_pos h𝔡.1) (absNorm_dvd_absNorm_of_le h𝔣)).trans h𝔡.2

theorem odd_of_mem_divisors (hodd : absNorm 𝔡 % 2 = 1) (h𝔣 : 𝔣 ∈ divisors 𝔡) :
    absNorm 𝔣 % 2 = 1 :=
  odd_of_le (dvd_iff_le.1 (mem_divisors.1 h𝔣).1) hodd

/-! ### The Möbius function of the ideals -/

theorem moebius_top : UniqueFactorizationMonoid.moebius (⊤ : Ideal (ℤ√2)) = 1 := by
  rw [← one_eq_top, UniqueFactorizationMonoid.moebius_one]

theorem moebius_prime (hp : 𝔭.IsPrime) (hp0 : 𝔭 ≠ ⊥) :
    UniqueFactorizationMonoid.moebius 𝔭 = -1 :=
  (prime_of_isPrime hp0 hp).irreducible.moebius_eq

theorem moebius_prime_pow (hp : 𝔭.IsPrime) {e : ℕ} (he : 2 ≤ e) :
    UniqueFactorizationMonoid.moebius (𝔭 ^ e) = 0 := by
  refine UniqueFactorizationMonoid.moebius_of_not_squarefree fun h => hp.ne_top ?_
  exact isUnit_iff.1 (h 𝔭 (by rw [← sq]; exact pow_dvd_pow 𝔭 he))

theorem moebius_mul (h : 𝔞 ⊔ 𝔟 = ⊤) :
    UniqueFactorizationMonoid.moebius (𝔞 * 𝔟) =
      UniqueFactorizationMonoid.moebius 𝔞 * UniqueFactorizationMonoid.moebius 𝔟 :=
  (isCoprime_iff_sup_eq.2 h).isRelPrime.moebius_mul

theorem abs_moebius_le (𝔞 : Ideal (ℤ√2)) : |UniqueFactorizationMonoid.moebius 𝔞| ≤ 1 := by
  by_cases h : Squarefree 𝔞
  · rw [h.moebius_eq, abs_pow, abs_neg, abs_one, one_pow]
  · rw [UniqueFactorizationMonoid.moebius_of_not_squarefree h, abs_zero]
    exact zero_le_one

/-- `μ(𝔢) χ(𝔢) / N𝔢`. -/
noncomputable def moebiusChi (𝔢 : Ideal (ℤ√2)) : ℝ :=
  (UniqueFactorizationMonoid.moebius 𝔢 * chi 𝔢 : ℤ) / absNorm 𝔢

theorem moebiusChi_top : moebiusChi ⊤ = 1 := by
  rw [moebiusChi, moebius_top, chi_top, absNorm_top]
  simp

theorem moebiusChi_mul (h : 𝔞 ⊔ 𝔟 = ⊤) : moebiusChi (𝔞 * 𝔟) = moebiusChi 𝔞 * moebiusChi 𝔟 := by
  simp only [moebiusChi, moebius_mul h, chi_mul, map_mul]
  push_cast
  ring

theorem abs_chi_le (𝔞 : Ideal (ℤ√2)) : |(chi 𝔞 : ℝ)| ≤ 1 := by
  rcases chi_mem 𝔞 with h | h | h <;> simp [h]

theorem abs_moebiusChi_le (𝔢 : Ideal (ℤ√2)) : |moebiusChi 𝔢| ≤ 1 / absNorm 𝔢 := by
  rw [moebiusChi, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  push_cast
  rw [abs_mul]
  have h1 : |((UniqueFactorizationMonoid.moebius 𝔢 : ℤ) : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]
    exact_mod_cast abs_moebius_le 𝔢
  calc |((UniqueFactorizationMonoid.moebius 𝔢 : ℤ) : ℝ)| * |(chi 𝔢 : ℝ)| ≤ 1 * 1 :=
        mul_le_mul h1 (abs_chi_le 𝔢) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `∑_{j ≤ e+1} μ(𝔭^j) χ(𝔭^j) / N𝔭^j = 1 - χ(𝔭)/N𝔭`. -/
theorem sum_moebiusChi_prime_pow (hp : 𝔭.IsPrime) (hp0 : 𝔭 ≠ ⊥) (e : ℕ) :
    ∑ j ∈ range (e + 2), moebiusChi (𝔭 ^ j) = 1 - chi 𝔭 / absNorm 𝔭 := by
  rw [sum_range_succ', sum_range_succ']
  have h0 : ∀ j ∈ range e, moebiusChi (𝔭 ^ (j + 1 + 1)) = 0 := by
    intro j _
    rw [moebiusChi, moebius_prime_pow hp (by omega), zero_mul, Int.cast_zero, zero_div]
  rw [sum_eq_zero h0, zero_add, zero_add, pow_one, pow_zero, one_eq_top, moebiusChi_top,
    moebiusChi, moebius_prime hp hp0]
  push_cast
  ring

/-- **The local density as a Möbius sum.** For `𝔡` of odd norm coprime to `c`,
`ρ_c(𝔡) = N𝔡 ∑_{𝔢 ∣ 𝔡} μ(𝔢) χ(𝔢) / N𝔢`. -/
theorem conicCard_eq_mul_sum (h𝔡 : 𝔡 ≠ ⊥) (hodd : absNorm 𝔡 % 2 = 1) (hc : 𝔡 ⊔ span {c} = ⊤) :
    (conicCard 𝔡 c : ℝ) = absNorm 𝔡 * ∑ 𝔢 ∈ divisors 𝔡, moebiusChi 𝔢 := by
  refine Ideal.induction_on_coprime (P := fun 𝔡 => absNorm 𝔡 % 2 = 1 → 𝔡 ⊔ span {c} = ⊤ →
    (conicCard 𝔡 c : ℝ) = absNorm 𝔡 * ∑ 𝔢 ∈ divisors 𝔡, moebiusChi 𝔢)
    (fun _ _ => by simp [conicCard_top, divisors_top, moebiusChi_top]) ?_ ?_ 𝔡 h𝔡 hodd hc
  · intro 𝔭 e hp hp0 hodd hc
    cases e with
    | zero => simp [conicCard_top, divisors_top, moebiusChi_top]
    | succ e =>
      have hle : 𝔭 ^ (e + 1) ≤ 𝔭 := Ideal.pow_le_self (Nat.succ_ne_zero e)
      have hodd' := odd_of_le hle hodd
      have hc' := notMem_of_coprime hc hle hp.ne_top
      have hρ := conicCard_prime hp hp0 hodd' hc'
      have hρ' : (conicCard 𝔭 c : ℝ) = absNorm 𝔭 - chi 𝔭 := by exact_mod_cast hρ
      have hN : (absNorm 𝔭 : ℝ) ≠ 0 := by exact_mod_cast (absNorm_pos hp0).ne'
      rw [conicCard_prime_pow hp hp0 hodd' hc', sum_divisors_prime_pow hp hp0,
        sum_moebiusChi_prime_pow hp hp0, map_pow]
      push_cast
      rw [hρ']
      field_simp
      ring
  · intro 𝔞 𝔟 hab ha0 hb0 ha hb hodd hc
    have h𝔞 : 𝔞 * 𝔟 ≤ 𝔞 := Ideal.mul_le_left
    have h𝔟 : 𝔞 * 𝔟 ≤ 𝔟 := Ideal.mul_le_right
    rw [conicCard_mul hab (mul_ne_zero ha0 hb0), sum_divisors_mul hab ha0 hb0, map_mul]
    have hmul : ∀ 𝔡₁ ∈ divisors 𝔞, ∀ 𝔡₂ ∈ divisors 𝔟,
        moebiusChi (𝔡₁ * 𝔡₂) = moebiusChi 𝔡₁ * moebiusChi 𝔡₂ := by
      intro 𝔡₁ h1 𝔡₂ h2
      refine moebiusChi_mul (top_le_iff.1 (hab ▸ sup_le_sup ?_ ?_))
      · exact dvd_iff_le.1 (mem_divisors.1 h1).1
      · exact dvd_iff_le.1 (mem_divisors.1 h2).1
    rw [sum_congr rfl fun 𝔡₁ h1 => sum_congr rfl fun 𝔡₂ h2 => hmul 𝔡₁ h1 𝔡₂ h2,
      ← sum_mul_sum]
    push_cast
    rw [ha (odd_of_le h𝔞 hodd) (coprime_of_le h𝔞 hc), hb (odd_of_le h𝔟 hodd) (coprime_of_le h𝔟 hc)]
    ring

/-- `ρ_c(𝔡) ≤ τ(𝔡) N𝔡`. -/
theorem conicCard_le (h𝔡 : 𝔡 ≠ ⊥) (hodd : absNorm 𝔡 % 2 = 1) (hc : 𝔡 ⊔ span {c} = ⊤) :
    (conicCard 𝔡 c : ℝ) ≤ (divisors 𝔡).card * absNorm 𝔡 := by
  rw [conicCard_eq_mul_sum h𝔡 hodd hc, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine sum_le_sum fun 𝔢 _ => (le_abs_self _).trans ((abs_moebiusChi_le 𝔢).trans ?_)
  rw [one_div]
  exact Nat.cast_inv_le_one _

/-- `N𝔡 ≤ τ(𝔡) ρ_c(𝔡)`: each prime power `𝔭^{j+1}` has `ρ_c = N𝔭^j (N𝔭 - χ(𝔭)) ≥ N𝔭^{j+1}/2`
and `j + 2 ≥ 2` divisors. -/
theorem absNorm_le_mul_conicCard (h𝔡 : 𝔡 ≠ ⊥) (hodd : absNorm 𝔡 % 2 = 1)
    (hc : 𝔡 ⊔ span {c} = ⊤) : absNorm 𝔡 ≤ (divisors 𝔡).card * conicCard 𝔡 c := by
  refine Ideal.induction_on_coprime (P := fun 𝔡 => absNorm 𝔡 % 2 = 1 → 𝔡 ⊔ span {c} = ⊤ →
    absNorm 𝔡 ≤ (divisors 𝔡).card * conicCard 𝔡 c)
    (fun _ _ => by simp [conicCard_top, divisors_top]) ?_ ?_ 𝔡 h𝔡 hodd hc
  · intro 𝔭 e hp hp0 hodd hc
    cases e with
    | zero => simp [conicCard_top, divisors_top]
    | succ e =>
      have hle : 𝔭 ^ (e + 1) ≤ 𝔭 := Ideal.pow_le_self (Nat.succ_ne_zero e)
      have hodd' := odd_of_le hle hodd
      have hc' := notMem_of_coprime hc hle hp.ne_top
      have hρ := conicCard_prime hp hp0 hodd' hc'
      have hpos := conicCard_prime_pos hp hp0 hodd' hc'
      have hq : absNorm 𝔭 ≤ 2 * conicCard 𝔭 c := by
        rcases chi_mem 𝔭 with h | h | h <;> rw [h] at hρ <;> omega
      rw [conicCard_prime_pow hp hp0 hodd' hc', card_divisors_prime_pow hp hp0, map_pow, pow_succ]
      calc absNorm 𝔭 ^ e * absNorm 𝔭 ≤ absNorm 𝔭 ^ e * (2 * conicCard 𝔭 c) :=
            Nat.mul_le_mul_left _ hq
        _ ≤ absNorm 𝔭 ^ e * ((e + 1 + 1) * conicCard 𝔭 c) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        _ = (e + 1 + 1) * (absNorm 𝔭 ^ e * conicCard 𝔭 c) := by ring
  · intro 𝔞 𝔟 hab ha0 hb0 ha hb hodd hc
    have h𝔞 : 𝔞 * 𝔟 ≤ 𝔞 := Ideal.mul_le_left
    have h𝔟 : 𝔞 * 𝔟 ≤ 𝔟 := Ideal.mul_le_right
    rw [conicCard_mul hab (mul_ne_zero ha0 hb0), card_divisors_mul hab ha0 hb0, map_mul]
    calc absNorm 𝔞 * absNorm 𝔟 ≤ ((divisors 𝔞).card * conicCard 𝔞 c) *
          ((divisors 𝔟).card * conicCard 𝔟 c) :=
          Nat.mul_le_mul (ha (odd_of_le h𝔞 hodd) (coprime_of_le h𝔞 hc))
            (hb (odd_of_le h𝔟 hodd) (coprime_of_le h𝔟 hc))
      _ = _ := by ring

/-- An ideal of odd norm is coprime to every power of `2`. -/
theorem sup_span_two_pow_eq_top (h𝔡 : 𝔡 ≠ ⊥) (hodd : absNorm 𝔡 % 2 = 1) (k : ℕ) :
    𝔡 ⊔ span {(2 : ℤ√2) ^ k} = ⊤ := by
  by_contra hne
  obtain ⟨𝔪, h𝔪, hle⟩ := exists_le_maximal _ hne
  have hd : 𝔡 ≤ 𝔪 := le_sup_left.trans hle
  have h2 : (2 : ℤ√2) ^ k ∈ 𝔪 := hle (mem_sup_right (mem_span_singleton_self _))
  have h0 : 𝔪 ≠ ⊥ := fun h => h𝔡 (le_bot_iff.1 (h ▸ hd))
  exact two_notMem_of_odd h𝔪.isPrime h0 (odd_of_le hd hodd) (h𝔪.isPrime.mem_of_pow_mem k h2)

/-- `𝔡 ∣ (c - N(x + y ω))` exactly when `(x, y)` lies on the conic modulo `𝔡`. -/
theorem dvd_span_sub_pnorm_iff (p : ℤ√2 × ℤ√2) :
    𝔡 ∣ span {c - pnorm sqrtd p} ↔ planeMk 𝔡 p ∈ conicSet 𝔡 c := by
  rw [dvd_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, mem_conicSet,
    planeMk_apply, map_pnorm, eq_comm]

/-! ### Divisor counts -/

/-- `τ(𝔡) ≤ τ(N𝔡)²`: the divisors of norm `n ∣ N𝔡` number `ν(n) ≤ τ(n) ≤ τ(N𝔡)`. -/
theorem card_divisors_le_sq (h𝔡 : 𝔡 ≠ ⊥) :
    (divisors 𝔡).card ≤ (absNorm 𝔡).divisors.card ^ 2 := by
  classical
  have hN := (absNorm_pos h𝔡).ne'
  have hsub : divisors 𝔡 ⊆ (absNorm 𝔡).divisors.biUnion idealsOfNorm := by
    intro 𝔢 h𝔢
    have hle : 𝔡 ≤ 𝔢 := dvd_iff_le.1 ((mem_divisors_of_ne_bot h𝔡).1 h𝔢)
    have h𝔢0 : absNorm 𝔢 ≠ 0 := (absNorm_pos fun h => h𝔡 (le_bot_iff.1 (h ▸ hle))).ne'
    rw [mem_biUnion]
    exact ⟨absNorm 𝔢, Nat.mem_divisors.2 ⟨absNorm_dvd_absNorm_of_le hle, hN⟩,
      (mem_idealsOfNorm h𝔢0).2 rfl⟩
  calc (divisors 𝔡).card ≤ ∑ n ∈ (absNorm 𝔡).divisors, (idealsOfNorm n).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ n ∈ (absNorm 𝔡).divisors, (absNorm 𝔡).divisors.card := by
        refine sum_le_sum fun n hn => ?_
        have h1 := idealCount_le n
        rw [idealCount_apply] at h1
        exact (Nat.cast_le.1 h1).trans
          (card_le_card (Nat.divisors_subset_of_dvd hN (Nat.dvd_of_mem_divisors hn)))
    _ = _ := by rw [sum_const, smul_eq_mul, sq]

theorem card_idealsOfNorm_le (n : ℕ) : (idealsOfNorm n).card ≤ n.divisors.card := by
  have h1 := idealCount_le n
  rw [idealCount_apply] at h1
  exact Nat.cast_le.1 h1

/-- `σ'(𝔣) ≤ τ(N𝔣) ∑_{e² ∣ N𝔣} e`. -/
theorem sqDivisorSum_le (h𝔣 : 𝔣 ≠ ⊥) :
    sqDivisorSum 𝔣 ≤ (absNorm 𝔣).divisors.card *
      ∑ e ∈ (absNorm 𝔣).divisors with e * e ∣ absNorm 𝔣, e := by
  classical
  have hN := (absNorm_pos h𝔣).ne'
  set t := (absNorm 𝔣).divisors.filter fun e => e * e ∣ absNorm 𝔣
  have hmaps : ∀ 𝔢 ∈ (divisors 𝔣).filter (fun 𝔢 => 𝔢 ^ 2 ∣ 𝔣), absNorm 𝔢 ∈ t := by
    intro 𝔢 h𝔢
    rw [mem_filter, mem_divisors_of_ne_bot h𝔣] at h𝔢
    have h2 : absNorm 𝔢 * absNorm 𝔢 ∣ absNorm 𝔣 := by
      rw [← map_mul, ← sq]
      exact absNorm_dvd_absNorm_of_le (dvd_iff_le.1 h𝔢.2)
    exact mem_filter.2 ⟨Nat.mem_divisors.2 ⟨(Nat.dvd_mul_right _ _).trans h2, hN⟩, h2⟩
  unfold sqDivisorSum
  rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
  refine sum_le_sum fun e he => ?_
  have he0 : e ≠ 0 := (Nat.pos_of_mem_divisors (mem_filter.1 he).1).ne'
  have hfib : ∀ 𝔢 ∈ ((divisors 𝔣).filter fun 𝔢 => 𝔢 ^ 2 ∣ 𝔣).filter (fun 𝔢 => absNorm 𝔢 = e),
      absNorm 𝔢 = e := fun 𝔢 h => (mem_filter.1 h).2
  rw [sum_congr rfl hfib, sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  calc _ ≤ (idealsOfNorm e).card := card_le_card fun 𝔢 h =>
        (mem_idealsOfNorm he0).2 (mem_filter.1 h).2
    _ ≤ e.divisors.card := card_idealsOfNorm_le e
    _ ≤ _ := card_le_card (Nat.divisors_subset_of_dvd hN
        (Nat.dvd_of_mem_divisors (mem_filter.1 he).1))

/-! ### Sums over the ideals of bounded norm -/

/-- `∑_{N𝔢 ≤ X} 1/N𝔢 ≤ (1 + log X)²`. -/
theorem sum_idealsLE_inv_le (X : ℕ) :
    ∑ 𝔢 ∈ idealsLE X, 1 / (absNorm 𝔢 : ℝ) ≤ (1 + Real.log X) ^ 2 := by
  rw [sum_idealsLE_comp_absNorm X (fun n => 1 / (n : ℝ))]
  refine le_trans (sum_le_sum fun n _ => ?_) (Nat.sum_Icc_card_divisors_div_le X)
  rw [mul_one_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast idealCount_le n

/-- `∑_{N𝔢 ≤ Y} χ(𝔢)² / N𝔢² ≤ 25/16`. -/
theorem sum_idealsLE_chi_sq_div_le (Y : ℕ) :
    ∑ 𝔢 ∈ idealsLE Y, (chi 𝔢 : ℝ) ^ 2 / (absNorm 𝔢 : ℝ) ^ 2 ≤ 25 / 16 := by
  have h := sum_idealsLE_comp_absNorm Y (fun n => ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) ^ 2 /
    (n : ℝ) ^ 2)
  change ∑ 𝔢 ∈ idealsLE Y, (chi 𝔢 : ℝ) ^ 2 / (absNorm 𝔢 : ℝ) ^ 2 = _ at h
  rw [h]
  refine le_trans (sum_le_sum fun n _ => ?_) (Nat.sum_Icc_odd_card_divisors_div_sq_le Y)
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  have hν : (idealCount n : ℝ) ≤ n.divisors.card := by exact_mod_cast idealCount_le n
  have hν0 : (0 : ℝ) ≤ idealCount n := by exact_mod_cast idealCount_nonneg n
  by_cases h2 : n % 2 = 0
  · rw [ite_eq_left h2, ite_eq_right (show ¬n % 2 = 1 by omega)]
    simp
  · rw [ite_eq_right h2, ite_eq_left (show n % 2 = 1 by omega)]
    have hsq : (((if n % 4 = 1 then 1 else -1 : ℤ) : ℝ)) ^ 2 = 1 := by split_ifs <;> simp
    rw [hsq, mul_one_div]
    exact div_le_div_of_nonneg_right hν (sq_nonneg _)

/-! ### The singular series -/

/-- `b(𝔢) = χ(𝔢)² μ(𝔢) / N𝔢²`, the weights in `χ ρ / N² = b ⋆ (χ / N)`. -/
noncomputable def seriesWeight (𝔢 : Ideal (ℤ√2)) : ℝ := chi 𝔢 * moebiusChi 𝔢 / absNorm 𝔢

theorem seriesWeight_top : seriesWeight ⊤ = 1 := by
  simp [seriesWeight, moebiusChi_top, chi_top]

theorem abs_seriesWeight_le (𝔢 : Ideal (ℤ√2)) :
    |seriesWeight 𝔢| ≤ (chi 𝔢 : ℝ) ^ 2 / (absNorm 𝔢 : ℝ) ^ 2 := by
  have h : seriesWeight 𝔢 = ((UniqueFactorizationMonoid.moebius 𝔢 : ℤ) : ℝ) *
      (chi 𝔢 : ℝ) ^ 2 / (absNorm 𝔢 : ℝ) ^ 2 := by
    rw [seriesWeight, moebiusChi]
    push_cast
    ring
  have h1 : |((UniqueFactorizationMonoid.moebius 𝔢 : ℤ) : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]
    exact_mod_cast abs_moebius_le 𝔢
  rw [h, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (chi 𝔢 : ℝ)),
    abs_of_nonneg (sq_nonneg (absNorm 𝔢 : ℝ))]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) h1) (sq_nonneg _)

/-- For `𝔢 𝔣 = 𝔡`: `b(𝔢) χ(𝔣)/N𝔣 = χ(𝔡) μ(𝔢)χ(𝔢)/(N𝔢 N𝔡)`. -/
theorem seriesWeight_mul_eq {p : Ideal (ℤ√2) × Ideal (ℤ√2)} (hp : p.1 * p.2 = 𝔡) :
    seriesWeight p.1 * ((chi p.2 : ℝ) / absNorm p.2) =
      chi 𝔡 / absNorm 𝔡 * moebiusChi p.1 := by
  rw [← hp, chi_mul, map_mul, seriesWeight]
  push_cast
  ring

/-- The weight sum `∑_{N𝔢 ≤ Y} b(𝔢) ≥ 7/16`. -/
theorem le_sum_seriesWeight {Y : ℕ} (hY : 1 ≤ Y) :
    7 / 16 ≤ ∑ 𝔢 ∈ idealsLE Y, seriesWeight 𝔢 := by
  classical
  have htop : (⊤ : Ideal (ℤ√2)) ∈ idealsLE Y := by
    rw [mem_idealsLE, absNorm_top]
    exact ⟨top_ne_bot, hY⟩
  have habs : ∑ 𝔢 ∈ idealsLE Y, |seriesWeight 𝔢| ≤ 25 / 16 :=
    (sum_le_sum fun 𝔢 _ => abs_seriesWeight_le 𝔢).trans (sum_idealsLE_chi_sq_div_le Y)
  rw [← add_sum_erase _ _ htop] at habs ⊢
  rw [seriesWeight_top] at habs ⊢
  rw [abs_one] at habs
  have : -∑ x ∈ (idealsLE Y).erase ⊤, |seriesWeight x| ≤ ∑ x ∈ (idealsLE Y).erase ⊤,
      seriesWeight x := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun 𝔢 _ => neg_abs_le _
  linarith

/-- `14/√⌊Y/n⌋ ≤ 20 n/√Y` for `1 ≤ n ≤ Y`. -/
theorem div_sqrt_div_le {Y n : ℕ} (hn : 1 ≤ n) (hnY : n ≤ Y) :
    14 / Real.sqrt (Y / n : ℕ) ≤ 20 * n / Real.sqrt Y := by
  have ht : 1 ≤ Y / n := (Nat.one_le_div_iff (by omega)).2 hnY
  have h2 : Y ≤ 2 * n * (Y / n) := by
    have := Nat.lt_mul_div_succ Y (show 0 < n by omega)
    nlinarith
  have hY : (0 : ℝ) < Real.sqrt Y := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < Y))
  have ht' : (0 : ℝ) < Real.sqrt (Y / n : ℕ) := Real.sqrt_pos.2 (by exact_mod_cast ht)
  rw [div_le_div_iff₀ ht' hY]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2' : (Y : ℝ) ≤ 2 * n * (Y / n : ℕ) := by exact_mod_cast h2
  have hsY := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) Y)
  have hst := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Y / n))
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, hsY, mul_pow, hst]
  nlinarith

/-- **The singular series.** For `c` coprime to every ideal of odd norm,
`∑_{N𝔡 ≤ Y} χ(𝔡) ρ_c(𝔡) / N𝔡² ≥ 7/32 - 20 (1 + log Y)² / √Y`. -/
theorem sum_idealsLE_chi_mul_conicCard_ge
    (hc : ∀ 𝔡 : Ideal (ℤ√2), 𝔡 ≠ ⊥ → absNorm 𝔡 % 2 = 1 → 𝔡 ⊔ span {c} = ⊤)
    {Y : ℕ} (hY : 1 ≤ Y) :
    7 / 32 - 20 * (1 + Real.log Y) ^ 2 / Real.sqrt Y ≤
      ∑ 𝔡 ∈ idealsLE Y, (chi 𝔡 : ℝ) * conicCard 𝔡 c / (absNorm 𝔡 : ℝ) ^ 2 := by
  set L : ℕ → ℝ := fun t => ∑ 𝔣 ∈ idealsLE t, (chi 𝔣 : ℝ) / absNorm 𝔣
  have hterm : ∀ 𝔡 ∈ idealsLE Y, (chi 𝔡 : ℝ) * conicCard 𝔡 c / (absNorm 𝔡 : ℝ) ^ 2 =
      ∑ p ∈ divisorsAntidiagonal 𝔡, seriesWeight p.1 * ((chi p.2 : ℝ) / absNorm p.2) := by
    intro 𝔡 h𝔡
    have h0 := (mem_idealsLE.1 h𝔡).1
    rw [sum_congr rfl fun p hp => seriesWeight_mul_eq (mem_divisorsAntidiagonal.1 hp).1,
      ← mul_sum, sum_divisorsAntidiagonal_fst 𝔡 moebiusChi]
    by_cases hodd : absNorm 𝔡 % 2 = 1
    · rw [conicCard_eq_mul_sum h0 hodd (hc 𝔡 h0 hodd)]
      have hN : (absNorm 𝔡 : ℝ) ≠ 0 := by exact_mod_cast (absNorm_pos h0).ne'
      field_simp
    · have : chi 𝔡 = 0 := by rw [chi_eq, ite_eq_left (by omega)]
      simp [this]
  rw [sum_congr rfl hterm, sum_idealsLE_sum_divisorsAntidiagonal]
  simp only [← mul_sum]
  have hsplit : ∑ 𝔢 ∈ idealsLE Y, seriesWeight 𝔢 * L (Y / absNorm 𝔢) =
      lValue * ∑ 𝔢 ∈ idealsLE Y, seriesWeight 𝔢 +
        ∑ 𝔢 ∈ idealsLE Y, seriesWeight 𝔢 * (L (Y / absNorm 𝔢) - lValue) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  change 7 / 32 - 20 * (1 + Real.log Y) ^ 2 / Real.sqrt Y ≤
    ∑ 𝔢 ∈ idealsLE Y, seriesWeight 𝔢 * L (Y / absNorm 𝔢)
  rw [hsplit]
  have hmain : 7 / 32 ≤ lValue * ∑ 𝔢 ∈ idealsLE Y, seriesWeight 𝔢 := by
    have h1 := one_half_le_lValue
    have h2 := le_sum_seriesWeight hY
    calc (7 / 32 : ℝ) = 1 / 2 * (7 / 16) := by norm_num
      _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (by linarith)
  have herr : |∑ 𝔢 ∈ idealsLE Y, seriesWeight 𝔢 * (L (Y / absNorm 𝔢) - lValue)| ≤
      20 * (1 + Real.log Y) ^ 2 / Real.sqrt Y := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hY' : (0 : ℝ) ≤ 20 / Real.sqrt Y := by positivity
    calc ∑ 𝔢 ∈ idealsLE Y, |seriesWeight 𝔢 * (L (Y / absNorm 𝔢) - lValue)|
        ≤ ∑ 𝔢 ∈ idealsLE Y, 20 / Real.sqrt Y * (1 / (absNorm 𝔢 : ℝ)) := by
          refine sum_le_sum fun 𝔢 h𝔢 => ?_
          obtain ⟨h0, hle⟩ := mem_idealsLE.1 h𝔢
          have hn := absNorm_pos h0
          have ht : 1 ≤ Y / absNorm 𝔢 := (Nat.one_le_div_iff hn).2 hle
          have hn' : (0 : ℝ) < absNorm 𝔢 := by exact_mod_cast hn
          rw [abs_mul]
          have hb : |seriesWeight 𝔢| ≤ 1 / (absNorm 𝔢 : ℝ) ^ 2 := by
            refine (abs_seriesWeight_le 𝔢).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
            have := abs_chi_le 𝔢
            rw [← sq_abs]
            nlinarith [abs_nonneg (chi 𝔢 : ℝ)]
          calc |seriesWeight 𝔢| * |L (Y / absNorm 𝔢) - lValue|
              ≤ 1 / (absNorm 𝔢 : ℝ) ^ 2 * (20 * absNorm 𝔢 / Real.sqrt Y) :=
                mul_le_mul hb ((abs_sum_idealsLE_chi_div_sub_le ht).trans
                  (div_sqrt_div_le hn hle)) (abs_nonneg _) (by positivity)
            _ = 20 / Real.sqrt Y * (1 / (absNorm 𝔢 : ℝ)) := by
                field_simp
      _ = 20 / Real.sqrt Y * ∑ 𝔢 ∈ idealsLE Y, 1 / (absNorm 𝔢 : ℝ) := by rw [mul_sum]
      _ ≤ 20 / Real.sqrt Y * (1 + Real.log Y) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_idealsLE_inv_le Y) hY'
      _ = _ := by ring
  have := neg_abs_le (∑ 𝔢 ∈ idealsLE Y, seriesWeight 𝔢 * (L (Y / absNorm 𝔢) - lValue))
  linarith

/-! ### The hyperbola bound -/

/-- **Hyperbola bound.** If `χ(𝔫) = 1`, `Y₋ ≤ Y ≤ Y₊` and `Y Y₋ ≤ N𝔫 ≤ Y Y₊`, then
`I(𝔫) ≥ 2 ∑_{𝔡 ∣ 𝔫, N𝔡 ≤ Y} χ(𝔡) - #{𝔡 ∣ 𝔫 : Y₋ ≤ N𝔡 ≤ Y₊}`: the divisors pair off as
`𝔡 ↔ 𝔫/𝔡` with equal characters, and a pair with both or neither norm at most `Y` has its
norms in `[Y₋, Y₊]`. -/
theorem sub_card_filter_le_divisorSum (hχ : chi 𝔫 = 1) {Y Ylo Yhi : ℕ} (hY : 0 < Y)
    (hlo : Ylo ≤ Y) (hhi : Y ≤ Yhi) (h1 : Y * Ylo ≤ absNorm 𝔫) (h2 : absNorm 𝔫 ≤ Y * Yhi) :
    2 * ∑ 𝔡 ∈ divisors 𝔫 with absNorm 𝔡 ≤ Y, chi 𝔡 -
        (#{𝔡 ∈ divisors 𝔫 | Ylo ≤ absNorm 𝔡 ∧ absNorm 𝔡 ≤ Yhi} : ℤ) ≤ divisorSum 𝔫 := by
  classical
  set A : Ideal (ℤ√2) → ℤ := fun 𝔡 => if absNorm 𝔡 ≤ Y then 1 else 0
  set W : Ideal (ℤ√2) → ℤ := fun 𝔡 => if Ylo ≤ absNorm 𝔡 ∧ absNorm 𝔡 ≤ Yhi then 1 else 0
  have key : ∀ p ∈ divisorsAntidiagonal 𝔫,
      2 * (A p.1 * chi p.1) - W p.1 ≤ A p.1 * chi p.1 + (1 - A p.swap.1) * chi p.swap.1 := by
    intro p hp
    rw [mem_divisorsAntidiagonal] at hp
    have hNN : absNorm p.1 * absNorm p.2 = absNorm 𝔫 := by rw [← map_mul, hp.1]
    have hχ2 : chi p.2 = chi p.1 := chi_eq_of_mul (hp.1 ▸ hχ)
    simp only [A, W, Prod.fst_swap, hχ2]
    rcases chi_mem p.1 with h | h | h <;> rw [h] <;>
    by_cases ha : absNorm p.1 ≤ Y <;> by_cases hb : absNorm p.2 ≤ Y <;>
    simp only [ha, hb, ↓reduceIte] <;>
    first
    | omega
    | (have hw1 : Ylo ≤ absNorm p.1 := by
        by_contra hw
        have : absNorm p.1 * absNorm p.2 < Ylo * Y :=
          Nat.mul_lt_mul_of_lt_of_le (by omega) hb hY
        nlinarith
       rw [ite_eq_left ⟨hw1, ha.trans hhi⟩]
       omega)
    | (have hw2 : absNorm p.1 ≤ Yhi := by
        by_contra hw
        have : Y * Yhi < absNorm p.2 * absNorm p.1 :=
          Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
        rw [mul_comm (absNorm p.2)] at this
        omega
       rw [ite_eq_left ⟨hlo.trans (by omega), hw2⟩]
       omega)
  have hsum := sum_le_sum key
  rw [sum_add_distrib, sum_divisorsAntidiagonal_swap 𝔫 (fun p => (1 - A p.1) * chi p.1),
    ← sum_add_distrib, sum_sub_distrib, ← mul_sum] at hsum
  rw [sum_divisorsAntidiagonal_fst 𝔫 (fun 𝔡 => A 𝔡 * chi 𝔡),
    sum_divisorsAntidiagonal_fst 𝔫 W,
    sum_divisorsAntidiagonal_fst 𝔫 (fun 𝔡 => A 𝔡 * chi 𝔡 + (1 - A 𝔡) * chi 𝔡)] at hsum
  have hs1 : ∑ 𝔡 ∈ divisors 𝔫, A 𝔡 * chi 𝔡 = ∑ 𝔡 ∈ divisors 𝔫 with absNorm 𝔡 ≤ Y, chi 𝔡 := by
    rw [sum_filter]
    exact sum_congr rfl fun 𝔡 _ => by simp only [A]; split_ifs <;> simp
  have hs2 : ∑ 𝔡 ∈ divisors 𝔫, W 𝔡 =
      (#{𝔡 ∈ divisors 𝔫 | Ylo ≤ absNorm 𝔡 ∧ absNorm 𝔡 ≤ Yhi} : ℤ) := by
    rw [card_filter]
    push_cast
    rfl
  have hs3 : ∑ 𝔡 ∈ divisors 𝔫, (A 𝔡 * chi 𝔡 + (1 - A 𝔡) * chi 𝔡) = divisorSum 𝔫 := by
    rw [divisorSum]
    exact sum_congr rfl fun 𝔡 _ => by ring
  rw [hs1, hs2, hs3] at hsum
  exact hsum

end CliffordTExact.NormSum
