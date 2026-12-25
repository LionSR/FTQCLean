/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Kloosterman.DivisorSum
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Ideals of `ℤ[√2]` of given norm

`ν(n)`, the number of ideals of `ℤ[√2]` of norm `n`, is `∑_{d ∣ n} χ₈(d)`
(`card_idealsOfNorm_eq`): `2` ramifies, primes `p ≡ ±1 (mod 8)` split and primes
`p ≡ ±3 (mod 8)` stay inert. Consequently the sum of `χ(𝔡) F(N𝔡)` over the nonzero ideals of
norm at most `t` is the sum of `χ₄(n) ν(n) F(n)` over `1 ≤ n ≤ t`
(`sum_idealsLE_chi_mul`), with `χ₄(n) ν(n) = ∑_{d e = n} χ₋₈(d) χ₄(e)`
(`chi4_mul_card_idealsOfNorm`, `χ₋₈ = χ₈'`).
-/

namespace CliffordTExact.NormSum

open Ideal Finset Zsqrtd ArithmeticFunction

/-- The ideals of `ℤ[√2]` of norm `n` (empty for `n = 0`). -/
noncomputable def idealsOfNorm (n : ℕ) : Finset (Ideal (ℤ√2)) :=
  (divisors (span {(n : ℤ√2)})).filter fun 𝔡 => absNorm 𝔡 = n

theorem span_natCast_ne_bot {n : ℕ} (hn : n ≠ 0) : span {(n : ℤ√2)} ≠ ⊥ := by
  rw [Ne, span_singleton_eq_bot]
  exact_mod_cast hn

theorem dvd_span_absNorm (𝔡 : Ideal (ℤ√2)) : 𝔡 ∣ span {((absNorm 𝔡 : ℕ) : ℤ√2)} := by
  rw [dvd_iff_le, span_singleton_le_iff_mem]
  exact absNorm_mem 𝔡

theorem mem_idealsOfNorm {n : ℕ} (hn : n ≠ 0) {𝔡 : Ideal (ℤ√2)} :
    𝔡 ∈ idealsOfNorm n ↔ absNorm 𝔡 = n := by
  rw [idealsOfNorm, mem_filter, mem_divisors_of_ne_bot (span_natCast_ne_bot hn)]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [← h]
  exact dvd_span_absNorm 𝔡

theorem idealsOfNorm_zero : idealsOfNorm 0 = ∅ := by
  rw [idealsOfNorm, Nat.cast_zero, span_singleton_eq_bot.2 rfl]
  ext 𝔡
  simp [mem_divisors]

theorem absNorm_span_natCast (n : ℕ) : absNorm (span {(n : ℤ√2)}) = n ^ 2 := by
  rw [absNorm_span_singleton_two, norm_natCast, Int.natAbs_mul, Int.natAbs_natCast, sq]

/-- The number of ideals of norm `n` as a sum over divisors of `(n)`. -/
theorem card_idealsOfNorm (n : ℕ) :
    ((idealsOfNorm n).card : ℤ) =
      ∑ 𝔡 ∈ divisors (span {(n : ℤ√2)}), if absNorm 𝔡 = n then 1 else 0 := by
  rw [idealsOfNorm, card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

theorem sup_span_natCast_eq_top {m n : ℕ} (h : m.Coprime n) :
    span {(m : ℤ√2)} ⊔ span {(n : ℤ√2)} = ⊤ := by
  obtain ⟨a, b, hab⟩ : IsCoprime (m : ℤ) n := Nat.isCoprime_iff_coprime.2 h
  have h1 : ((a * m + b * n : ℤ) : ℤ√2) = 1 := by rw [hab, Int.cast_one]
  rw [eq_top_iff_one, ← h1]
  push_cast
  exact add_mem (mem_sup_left (mul_mem_left _ _ (mem_span_singleton_self _)))
    (mem_sup_right (mul_mem_left _ _ (mem_span_singleton_self _)))

theorem card_idealsOfNorm_mul {m n : ℕ} (h : m.Coprime n) :
    (idealsOfNorm (m * n)).card = (idealsOfNorm m).card * (idealsOfNorm n).card := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [idealsOfNorm_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [idealsOfNorm_zero]
  have key : ∀ 𝔡₁ ∈ divisors (span {(m : ℤ√2)}), ∀ 𝔡₂ ∈ divisors (span {(n : ℤ√2)}),
      (absNorm 𝔡₁ * absNorm 𝔡₂ = m * n ↔ absNorm 𝔡₁ = m ∧ absNorm 𝔡₂ = n) := by
    intro 𝔡₁ h₁ 𝔡₂ h₂
    rw [mem_divisors_of_ne_bot (span_natCast_ne_bot hm), dvd_iff_le] at h₁
    rw [mem_divisors_of_ne_bot (span_natCast_ne_bot hn), dvd_iff_le] at h₂
    have d₁ : absNorm 𝔡₁ ∣ m ^ 2 := absNorm_span_natCast m ▸ absNorm_dvd_absNorm_of_le h₁
    have d₂ : absNorm 𝔡₂ ∣ n ^ 2 := absNorm_span_natCast n ▸ absNorm_dvd_absNorm_of_le h₂
    refine ⟨fun hmn => ?_, fun ⟨e₁, e₂⟩ => by rw [e₁, e₂]⟩
    have c₁ : (absNorm 𝔡₁).Coprime n := Nat.Coprime.coprime_dvd_left d₁ (h.pow_left 2)
    have c₂ : (absNorm 𝔡₂).Coprime m := Nat.Coprime.coprime_dvd_left d₂ (h.symm.pow_left 2)
    have f₁ : absNorm 𝔡₁ ∣ m := c₁.dvd_of_dvd_mul_right ⟨absNorm 𝔡₂, hmn.symm⟩
    have f₂ : absNorm 𝔡₂ ∣ n := c₂.dvd_of_dvd_mul_left ⟨absNorm 𝔡₁, by rw [← hmn, mul_comm]⟩
    have l₁ := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) f₁
    have l₂ := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) f₂
    constructor
    · by_contra hne
      have : absNorm 𝔡₁ * absNorm 𝔡₂ < m * n :=
        Nat.mul_lt_mul_of_lt_of_le (lt_of_le_of_ne l₁ hne) l₂ (Nat.pos_of_ne_zero hn)
      omega
    · by_contra hne
      have : absNorm 𝔡₁ * absNorm 𝔡₂ < m * n :=
        Nat.mul_lt_mul_of_le_of_lt l₁ (lt_of_le_of_ne l₂ hne) (Nat.pos_of_ne_zero hm)
      omega
  have : ((idealsOfNorm (m * n)).card : ℤ) =
      ((idealsOfNorm m).card : ℤ) * (idealsOfNorm n).card := by
    rw [card_idealsOfNorm, card_idealsOfNorm, card_idealsOfNorm, sum_mul_sum, Nat.cast_mul,
      ← span_singleton_mul_span_singleton, sum_divisors_mul (sup_span_natCast_eq_top h)
        (span_natCast_ne_bot hm) (span_natCast_ne_bot hn)]
    refine sum_congr rfl fun 𝔡₁ h₁ => sum_congr rfl fun 𝔡₂ h₂ => ?_
    by_cases e₁ : absNorm 𝔡₁ = m <;> by_cases e₂ : absNorm 𝔡₂ = n <;>
      simp [map_mul, key 𝔡₁ h₁ 𝔡₂ h₂, e₁, e₂, hm, hn]
  exact_mod_cast this

/-- The number of ideals of norm `n`. -/
noncomputable def idealCount : ArithmeticFunction ℤ :=
  ⟨fun n => (idealsOfNorm n).card, by simp [idealsOfNorm_zero]⟩

theorem idealCount_apply (n : ℕ) : idealCount n = (idealsOfNorm n).card := rfl

theorem idealsOfNorm_one : idealsOfNorm 1 = {⊤} := by
  ext 𝔡
  rw [mem_idealsOfNorm one_ne_zero, absNorm_eq_one_iff, mem_singleton]

theorem isMultiplicative_idealCount : idealCount.IsMultiplicative := by
  refine ⟨by simp [idealCount_apply, idealsOfNorm_one], fun {m n} h => ?_⟩
  simp only [idealCount_apply, card_idealsOfNorm_mul h, Nat.cast_mul]

/-- The count of ideals dividing a power of a prime `𝔭` with a given norm. -/
theorem card_idealsOfNorm_of_span_eq {n e : ℕ} {𝔭 : Ideal (ℤ√2)}
    (hp : 𝔭.IsPrime) (hp0 : 𝔭 ≠ ⊥) (h : span {(n : ℤ√2)} = 𝔭 ^ e) :
    ((idealsOfNorm n).card : ℤ) = ∑ j ∈ range (e + 1), if absNorm 𝔭 ^ j = n then 1 else 0 := by
  rw [card_idealsOfNorm, h, sum_divisors_prime_pow hp hp0]
  simp only [map_pow]

/-- `(√2)` is a prime of norm `2` and `(2) = (√2)²`. -/
theorem isPrime_span_sqrtd : (span {(sqrtd : ℤ√2)}).IsPrime :=
  isPrime_of_irreducible_absNorm (by rw [absNorm_span_sqrtd]; exact Nat.prime_two)

theorem span_sqrtd_ne_bot : span {(sqrtd : ℤ√2)} ≠ ⊥ := by
  rw [Ne, span_singleton_eq_bot]
  decide

theorem card_idealsOfNorm_two_pow (e : ℕ) : (idealsOfNorm (2 ^ e)).card = 1 := by
  have h : span {((2 ^ e : ℕ) : ℤ√2)} = span {sqrtd} ^ (2 * e) := by
    rw [pow_mul, sq, span_singleton_mul_span_singleton, dmuld, span_singleton_pow]
    norm_num
  have := card_idealsOfNorm_of_span_eq isPrime_span_sqrtd span_sqrtd_ne_bot h
  rw [absNorm_span_sqrtd] at this
  simp only [Nat.pow_right_injective le_rfl |>.eq_iff, sum_ite_eq', mem_range] at this
  rw [ite_eq_left (by omega)] at this
  exact_mod_cast this

/-- A rational prime `p` with `2` not a square mod `p` stays prime in `ℤ[√2]`. -/
theorem prime_natCast_of_not_isSquare {p : ℕ} [hp : Fact p.Prime]
    (h : ¬ IsSquare (2 : ZMod p)) : Prime (p : ℤ√2) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp.out
  have hcast : ((p : ℤ) : ℤ√2) = (p : ℤ√2) := Int.cast_natCast p
  refine ⟨by exact_mod_cast hp.out.ne_zero, fun hu => ?_, fun x y hxy => ?_⟩
  · have := (isUnit_iff_norm_isUnit _).1 hu
    rw [norm_natCast, Int.isUnit_iff] at this
    have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
    rcases this with h1 | h1 <;> nlinarith
  rw [← hcast] at hxy ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨hx, hy⟩ := hcon
  -- `p ∤ N(x)`
  have hNx : ¬ (p : ℤ) ∣ x.norm := by
    intro hd
    apply hx
    rw [intCast_dvd]
    have hd' : ((x.re : ZMod p)) ^ 2 = 2 * (x.im : ZMod p) ^ 2 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
      rw [norm_def] at this
      push_cast at this
      linear_combination this
    by_cases him : (x.im : ZMod p) = 0
    · rw [him] at hd'
      have hre : (x.re : ZMod p) = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (by rw [hd']; ring)
      exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hre,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 him⟩
    · exact absurd ⟨x.re / x.im, by field_simp; linear_combination -hd'⟩ h
  have hdvd : ((p : ℤ) : ℤ√2) ∣ ((x.norm : ℤ) : ℤ√2) * y := by
    rw [norm_eq_mul_conj, mul_comm x, mul_assoc]
    exact Dvd.dvd.mul_left hxy _
  rw [intCast_dvd] at hdvd
  simp only [re_mul, re_intCast, im_intCast, zero_mul, mul_zero, add_zero, im_mul] at hdvd
  apply hy
  rw [intCast_dvd]
  exact ⟨(hpZ.dvd_or_dvd hdvd.1).resolve_left hNx,
    (hpZ.dvd_or_dvd (by simpa using hdvd.2)).resolve_left hNx⟩

theorem card_idealsOfNorm_inert {p : ℕ} [hp : Fact p.Prime] (h : ¬ IsSquare (2 : ZMod p))
    (e : ℕ) : ((idealsOfNorm (p ^ e)).card : ℤ) = ∑ j ∈ range (e + 1), (-1 : ℤ) ^ j := by
  have hpr := prime_natCast_of_not_isSquare h
  have hP : (span {(p : ℤ√2)}).IsPrime := (span_singleton_prime hpr.ne_zero).2 hpr
  have hP0 : span {(p : ℤ√2)} ≠ ⊥ := span_natCast_ne_bot hp.out.ne_zero
  have hs : span {((p ^ e : ℕ) : ℤ√2)} = span {(p : ℤ√2)} ^ e := by
    rw [span_singleton_pow, Nat.cast_pow]
  rw [card_idealsOfNorm_of_span_eq hP hP0 hs,
    absNorm_span_natCast, neg_one_geom_sum]
  have hinj : ∀ j, p ^ (2 * j) = p ^ e ↔ 2 * j = e := fun j =>
    (Nat.pow_right_injective hp.out.two_le).eq_iff
  simp only [← pow_mul, hinj]
  by_cases he : Even e
  · obtain ⟨k, rfl⟩ := he
    have hk : ¬ Even (k + k + 1) := by rw [Nat.even_add_one, not_not]; exact ⟨k, rfl⟩
    rw [ite_eq_right hk, sum_eq_single k]
    · simp [two_mul]
    · intro j _ hj
      rw [ite_eq_right (by omega)]
    · intro hk
      exact absurd (mem_range.2 (by omega)) hk
  · rw [ite_eq_left (Nat.even_add_one.2 he), sum_eq_zero]
    intro j _
    rw [ite_eq_right (by rintro rfl; exact he ⟨j, two_mul j⟩)]

/-- An odd rational prime `p` with `p ∣ x² - 2` splits:
`(p) = (p, x + √2)(p, x - √2)`, two coprime ideals of norm `p`. -/
theorem exists_split {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {x : ℤ} (hx : (p : ℤ) ∣ x ^ 2 - 2) :
    ∃ 𝔭 𝔮 : Ideal (ℤ√2), span {(p : ℤ√2)} = 𝔭 * 𝔮 ∧ 𝔭 ⊔ 𝔮 = ⊤ ∧ absNorm 𝔭 = p ∧
      absNorm 𝔮 = p := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hp2' : ¬ (p : ℤ) ∣ 2 := fun h => by
    have := Int.le_of_dvd two_pos h
    have := hp.two_le
    omega
  have hndvd : ¬ (p : ℤ) ∣ 2 * x := by
    intro h
    rcases hpZ.dvd_or_dvd h with h | h
    · exact hp2' h
    · exact hp2' (by simpa using dvd_sub (dvd_pow h two_ne_zero) hx)
  obtain ⟨a, b, hab⟩ := (hpZ.coprime_iff_not_dvd).2 hndvd
  obtain ⟨k, hk⟩ := hx
  set P : ℤ√2 := (p : ℤ√2)
  set u : ℤ√2 := ⟨x, 1⟩
  set v : ℤ√2 := ⟨x, -1⟩
  have hPre : P.re = p := by simp [P]
  have hPim : P.im = 0 := by simp [P]
  have hprod : span {P} = span {P, u} * span {P, v} := by
    rw [span_pair_mul_span_pair]
    refine le_antisymm ?_ ?_
    · rw [span_singleton_le_iff_mem]
      have hP : P = (a : ℤ√2) * (P * P) + (b : ℤ√2) * (P * v) + (b : ℤ√2) * (u * P) := by
        ext
        · simp only [P, u, v, re_add, re_mul, re_intCast, re_natCast, im_intCast, im_natCast]
          linear_combination -(p : ℤ) * hab
        · simp only [P, u, v, im_add, im_mul, re_intCast, re_natCast, im_intCast, im_natCast]
          ring
      have hmem : (a : ℤ√2) * (P * P) + (b : ℤ√2) * (P * v) + (b : ℤ√2) * (u * P) ∈
          span {P * P, P * v, u * P, u * v} :=
        add_mem (add_mem (mul_mem_left _ _ (subset_span (by simp)))
          (mul_mem_left _ _ (subset_span (by simp)))) (mul_mem_left _ _ (subset_span (by simp)))
      rwa [← hP] at hmem
    · rw [span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rw [SetLike.mem_coe, mem_span_singleton]
      rcases hz with rfl | rfl | rfl | rfl
      · exact dvd_mul_right _ _
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _
      · refine ⟨(k : ℤ√2), ?_⟩
        ext
        · simp only [P, u, v, re_mul, re_intCast, re_natCast, im_intCast, im_natCast]
          linear_combination hk
        · simp only [P, u, v, im_mul, re_intCast, re_natCast, im_intCast, im_natCast]
          ring
  have hsup : span {P, u} ⊔ span {P, v} = ⊤ := by
    rw [eq_top_iff_one]
    have h1 : (1 : ℤ√2) = (a : ℤ√2) * P + (b : ℤ√2) * u + (b : ℤ√2) * v := by
      ext
      · simp only [P, u, v, re_add, re_mul, re_intCast, re_natCast, im_intCast, im_natCast,
          re_one]
        linear_combination -hab
      · simp only [P, u, v, im_add, im_mul, re_intCast, re_natCast, im_intCast, im_natCast,
          im_one]
        ring
    have hmem : (a : ℤ√2) * P + (b : ℤ√2) * u + (b : ℤ√2) * v ∈ span {P, u} ⊔ span {P, v} :=
      add_mem (add_mem (mem_sup_left (mul_mem_left _ _ (subset_span (by simp))))
        (mem_sup_left (mul_mem_left _ _ (subset_span (by simp)))))
        (mem_sup_right (mul_mem_left _ _ (subset_span (by simp))))
    rwa [← h1] at hmem
  -- neither factor is the unit ideal
  have hne : ∀ w : ℤ√2, w.im = 1 ∨ w.im = -1 → ∀ 𝔞 : Ideal (ℤ√2), w ∈ 𝔞 → span {P} ≠ 𝔞 := by
    intro w hw 𝔞 hw𝔞 he
    rw [← he, mem_span_singleton, show P = ((p : ℤ) : ℤ√2) by simp [P], intCast_dvd] at hw𝔞
    have h1 : (p : ℤ) ∣ 1 := by
      rcases hw with hw | hw
      · exact hw ▸ hw𝔞.2
      · exact (dvd_neg.2 (hw ▸ hw𝔞.2))
    have := Int.le_of_dvd one_pos h1
    have := hp.two_le
    omega
  have hp1 : span {P, u} ≠ ⊤ := fun h =>
    hne v (Or.inr rfl) (span {P, v}) (subset_span (by simp)) (by rw [hprod, h, top_mul])
  have hq1 : span {P, v} ≠ ⊤ := fun h =>
    hne u (Or.inl rfl) (span {P, u}) (subset_span (by simp)) (by rw [hprod, h, mul_top])
  have hN : absNorm (span {P, u}) * absNorm (span {P, v}) = p ^ 2 := by
    rw [← map_mul, ← hprod, absNorm_span_natCast]
  have hNp : absNorm (span {P, u}) = p := by
    obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro _ hN)
    interval_cases i
    · exact absurd (absNorm_eq_one_iff.1 (by simpa using he)) hp1
    · simpa using he
    · rw [he] at hN
      have : absNorm (span {P, v}) = 1 :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (hN.trans (mul_one _).symm)
      exact absurd (absNorm_eq_one_iff.1 this) hq1
  refine ⟨span {P, u}, span {P, v}, hprod, hsup, hNp, ?_⟩
  rw [hNp, sq] at hN
  exact Nat.eq_of_mul_eq_mul_left hp.pos hN

theorem isPrime_of_absNorm_prime {𝔭 : Ideal (ℤ√2)} {p : ℕ} (hp : p.Prime) (h : absNorm 𝔭 = p) :
    𝔭.IsPrime ∧ 𝔭 ≠ ⊥ :=
  ⟨isPrime_of_irreducible_absNorm (h ▸ hp), fun h0 => by
    rw [h0, absNorm_bot] at h
    exact hp.ne_zero h.symm⟩

theorem card_idealsOfNorm_split {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {x : ℤ}
    (hx : (p : ℤ) ∣ x ^ 2 - 2) (e : ℕ) : (idealsOfNorm (p ^ e)).card = e + 1 := by
  obtain ⟨𝔭, 𝔮, hpq, hsup, h𝔭, h𝔮⟩ := exists_split hp hp2 hx
  obtain ⟨hP, hP0⟩ := isPrime_of_absNorm_prime hp h𝔭
  obtain ⟨hQ, hQ0⟩ := isPrime_of_absNorm_prime hp h𝔮
  have hsup' : 𝔭 ^ e ⊔ 𝔮 ^ e = ⊤ := by
    rw [← isCoprime_iff_sup_eq] at hsup ⊢
    exact hsup.pow
  have hs : span {((p ^ e : ℕ) : ℤ√2)} = 𝔭 ^ e * 𝔮 ^ e := by
    rw [Nat.cast_pow, ← span_singleton_pow, hpq, mul_pow]
  have : ((idealsOfNorm (p ^ e)).card : ℤ) = e + 1 := by
    rw [card_idealsOfNorm, hs, sum_divisors_mul hsup' (pow_ne_zero _ hP0) (pow_ne_zero _ hQ0),
      sum_divisors_prime_pow hP hP0]
    have hinner : ∀ i ∈ range (e + 1), (∑ 𝔡₂ ∈ divisors (𝔮 ^ e),
        if absNorm (𝔭 ^ i * 𝔡₂) = p ^ e then (1 : ℤ) else 0) = 1 := by
      intro i hi
      rw [mem_range] at hi
      rw [sum_divisors_prime_pow hQ hQ0]
      simp only [map_mul, map_pow, h𝔭, h𝔮, ← pow_add,
        (Nat.pow_right_injective hp.two_le).eq_iff]
      rw [sum_eq_single (e - i)]
      · rw [ite_eq_left (by omega)]
      · intro j _ hj
        rw [ite_eq_right (by omega)]
      · intro h
        exact absurd (mem_range.2 (by omega)) h
    rw [sum_congr rfl hinner]
    simp
  exact_mod_cast this

/-- `χ₈` as an arithmetic function. -/
noncomputable def chi8 : ArithmeticFunction ℤ := ⟨fun n => ZMod.χ₈ n, by simp⟩

theorem chi8_apply (n : ℕ) : chi8 n = ZMod.χ₈ n := rfl

theorem isMultiplicative_chi8 : chi8.IsMultiplicative :=
  ⟨by simp [chi8_apply], fun {m n} _ => by rw [chi8_apply, chi8_apply, chi8_apply, Nat.cast_mul,
    map_mul]⟩

/-- **Splitting law of `ℤ[√2]`.** The number of ideals of norm `n` is `∑_{d ∣ n} χ₈(d)`. -/
theorem idealCount_eq :
    idealCount =
      ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) * chi8 := by
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ isMultiplicative_idealCount _
    (isMultiplicative_zeta.natCast.mul isMultiplicative_chi8)).2 fun p e hp => ?_
  rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp, idealCount_apply]
  simp only [chi8_apply, Nat.cast_pow, map_pow]
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [card_idealsOfNorm_two_pow, sum_range_succ']
    simp
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := hp.eq_one_or_self_of_dvd 2 |> fun h => by
    by_contra h'
    rcases h (Nat.dvd_of_mod_eq_zero (by omega)) with h | h <;> omega
  by_cases hsq : IsSquare (2 : ZMod p)
  · have h8 := (ZMod.exists_sq_eq_two_iff hp2).1 hsq
    have hχ : ZMod.χ₈ (p : ZMod 8) = 1 := by
      rw [ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (by omega), ite_eq_left h8]
    obtain ⟨y, hy⟩ := hsq
    have hx : (p : ℤ) ∣ ((y.val : ℤ)) ^ 2 - 2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val]
      linear_combination -hy
    rw [card_idealsOfNorm_split hp hp2 hx, hχ]
    simp
  · have h8 : ¬ (p % 8 = 1 ∨ p % 8 = 7) := fun h => hsq ((ZMod.exists_sq_eq_two_iff hp2).2 h)
    have hχ : ZMod.χ₈ (p : ZMod 8) = -1 := by
      rw [ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (by omega), ite_eq_right h8]
    rw [card_idealsOfNorm_inert hsq, hχ]

/-- `χ₄(n) ν(n) = ∑_{d e = n} χ₈'(d) χ₄(e)`, the Dirichlet convolution of `χ₋₈ = χ₈'` and
`χ₋₄ = χ₄`. -/
theorem chi4_mul_idealCount (n : ℕ) :
    ZMod.χ₄ n * idealCount n =
      ∑ x ∈ n.divisorsAntidiagonal, ZMod.χ₈' x.1 * ZMod.χ₄ x.2 := by
  rw [idealCount_eq, coe_zeta_mul_apply, mul_sum,
    Nat.sum_divisorsAntidiagonal (fun d e => ZMod.χ₈' d * ZMod.χ₄ e)]
  refine sum_congr rfl fun d hd => ?_
  have hn : (n : ZMod 4) = (d : ZMod 4) * ((n / d : ℕ) : ZMod 4) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  have h8 := ZMod.χ₈'_int_eq_χ₄_mul_χ₈ (d : ℤ)
  simp only [Int.cast_natCast] at h8
  rw [chi8_apply, hn, map_mul, h8]
  ring

/-- The nonzero ideals of `ℤ[√2]` of norm at most `t`. -/
noncomputable def idealsLE (t : ℕ) : Finset (Ideal (ℤ√2)) := (Icc 1 t).biUnion idealsOfNorm

theorem mem_idealsLE {t : ℕ} {𝔡 : Ideal (ℤ√2)} : 𝔡 ∈ idealsLE t ↔ 𝔡 ≠ ⊥ ∧ absNorm 𝔡 ≤ t := by
  rw [idealsLE, mem_biUnion]
  constructor
  · rintro ⟨n, hn, h⟩
    rw [mem_Icc] at hn
    rw [mem_idealsOfNorm (by omega)] at h
    refine ⟨fun h0 => ?_, h ▸ hn.2⟩
    rw [h0, absNorm_bot] at h
    omega
  · rintro ⟨h0, ht⟩
    have := absNorm_pos h0
    exact ⟨absNorm 𝔡, mem_Icc.2 ⟨this, ht⟩, (mem_idealsOfNorm this.ne').2 rfl⟩

theorem sum_idealsLE {M : Type*} [AddCommMonoid M] (t : ℕ) (F : Ideal (ℤ√2) → M) :
    ∑ 𝔡 ∈ idealsLE t, F 𝔡 = ∑ n ∈ Icc 1 t, ∑ 𝔡 ∈ idealsOfNorm n, F 𝔡 := by
  rw [idealsLE, sum_biUnion]
  intro m hm n hn hmn
  rw [Function.onFun, disjoint_left]
  intro 𝔡 h1 h2
  rw [mem_coe, mem_Icc] at hm hn
  rw [mem_idealsOfNorm (by omega)] at h1 h2
  exact hmn (h1.symm.trans h2)

/-- A sum of `F(N𝔡)` over the nonzero ideals of norm at most `t`. -/
theorem sum_idealsLE_comp_absNorm {R : Type*} [CommRing R] (t : ℕ) (F : ℕ → R) :
    ∑ 𝔡 ∈ idealsLE t, F (absNorm 𝔡) = ∑ n ∈ Icc 1 t, (idealCount n : R) * F n := by
  rw [sum_idealsLE]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_Icc] at hn
  have : ∀ 𝔡 ∈ idealsOfNorm n, F (absNorm 𝔡) = F n := by
    intro 𝔡 h
    rw [(mem_idealsOfNorm (by omega)).1 h]
  rw [sum_congr rfl this, sum_const, idealCount_apply, nsmul_eq_mul]
  push_cast
  ring

/-- The sum of `χ(𝔡) F(N𝔡)` over the nonzero ideals of norm at most `t` is
`∑_{1 ≤ n ≤ t} χ₄(n) ν(n) F(n)`. -/
theorem sum_idealsLE_chi_mul {R : Type*} [CommRing R] (t : ℕ) (F : ℕ → R) :
    ∑ 𝔡 ∈ idealsLE t, (chi 𝔡 : R) * F (absNorm 𝔡) =
      ∑ n ∈ Icc 1 t, ((ZMod.χ₄ n * idealCount n : ℤ) : R) * F n := by
  rw [sum_idealsLE]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_Icc] at hn
  have : ∀ 𝔡 ∈ idealsOfNorm n, (chi 𝔡 : R) * F (absNorm 𝔡) = (ZMod.χ₄ n : R) * F n := by
    intro 𝔡 h
    rw [chi, (mem_idealsOfNorm (by omega)).1 h]
  rw [sum_congr rfl this, sum_const, idealCount_apply, nsmul_eq_mul]
  push_cast
  ring

/-- `0 ≤ ν(n) ≤ τ(n)`. -/
theorem idealCount_le (n : ℕ) : idealCount n ≤ (n.divisors.card : ℤ) := by
  rw [idealCount_eq, coe_zeta_mul_apply, card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun d _ => ?_
  rw [chi8_apply, ZMod.χ₈_nat_eq_if_mod_eight]
  split_ifs <;> norm_num

theorem idealCount_nonneg (n : ℕ) : 0 ≤ idealCount n := by
  rw [idealCount_apply]
  positivity

end CliffordTExact.NormSum
