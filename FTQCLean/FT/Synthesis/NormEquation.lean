/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.ZOmegaEuclid
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# The norm equation `|t|² = ξ` for primes of `ℤ[√2]`

The approximation step of the synthesis of Clifford + `R_{π/8}` circuits (Gottesman,
Theorem 15.2; Ross–Selinger, `arXiv:1403.2975`, Section 7 and Appendix C) completes a candidate
`u ∈ ℤ[ω]` to an exact unitary by solving `|t|² = ξ`, `ξ = 2^k - |u|² ∈ ℤ[√2]`. This file proves
the case used by the algorithm: if `ξ = a + b√2` is totally positive and its norm
`a² - 2b²` is a rational prime `p ≡ 1 (mod 8)`, the equation has a solution
(`exists_normSq_eq_of_norm_prime`).

The proof: `p ≡ 1 (mod 8)` gives `r` with `p ∣ r⁴ + 1 = ∏ (r - ω^j)`, `j` odd. If `ξ` were
irreducible in `ℤ[ω]` it would be prime (Bézout), divide some `r - ω^j` and, being real, its
complex conjugate `r - ω^{-j}`, hence `ω^j - ω^{-j}` of field norm `4`. So `ξ` has a divisor `α`
of field norm `p`; `α` and `α†` are non-associated primes, so `α α† = |α|²` divides `ξ` with a
quotient that is a totally positive unit of `ℤ[√2]`, a norm by
`ZOmega.exists_normSq_eq_of_norm_one`.

The restriction to `p ≡ 1 (mod 8)` is necessary: `3 + √2` has norm `7` and is not of the form
`|t|²` (compare `ZOmega.not_exists_normSq_eq_seven`).
-/

namespace CliffordTExact

namespace ZOmega

/-- For a prime `p ≡ 1 (mod 8)` some integer `r` has `p ∣ r⁴ + 1`. -/
theorem exists_dvd_pow_four_add_one {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1) :
    ∃ r : ℤ, (p : ℤ) ∣ r ^ 4 + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]; omega)
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn ⟨0, by simp⟩
  have hpow : n ^ (p / 2) = -1 :=
    (ZMod.pow_div_two_eq_neg_one_or_one p hn0).resolve_left
      fun h => hn ((ZMod.euler_criterion p hn0).mpr h)
  refine ⟨((n ^ (p / 8)).val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, ← pow_mul, show p / 8 * 4 = p / 2 by omega, hpow]
  ring

/-- **Euclid's lemma** in `ℤ[ω]`: irreducible elements are prime. -/
theorem dvd_or_dvd_of_irreducible {x y z : ZOmega} (hx : Irreducible x) (h : x ∣ y * z) :
    x ∣ y ∨ x ∣ z := by
  obtain ⟨g, r, s, hg, ⟨k, hk⟩, hgy⟩ := exists_bezout x y
  rcases hx.isUnit_or_isUnit hk with hu | hu
  · obtain ⟨u, hu⟩ := hu.exists_right_inv
    right
    obtain ⟨m, hm⟩ := h
    refine ⟨u * r * z + u * s * m, ?_⟩
    linear_combination (-z) * hu + (u * z) * hg + (u * s) * hm
  · left
    obtain ⟨v, rfl⟩ := hu
    exact (Units.dvd_mul_right.mp ⟨1, by rw [mul_one, ← hk]⟩).trans hgy

/-- An element of prime field norm is irreducible. -/
theorem irreducible_of_fieldNorm_prime {x : ZOmega} {p : ℕ} (hp : p.Prime)
    (h : fieldNorm x = p) : Irreducible x := by
  simp only [irreducible_iff, isUnit_iff_fieldNorm_eq_one, h]
  refine ⟨by exact_mod_cast hp.ne_one, fun y z hyz => ?_⟩
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (fieldNorm_nonneg y)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (fieldNorm_nonneg z)
  have hmn : m * n = p := by
    have := congrArg fieldNorm hyz
    rw [fieldNorm_mul, h, hm, hn] at this
    exact_mod_cast this.symm
  rw [hm, hn]
  rcases Nat.prime_mul_iff.mp (hmn ▸ hp) with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Complex conjugation on `ℤ[ω]` is an involution. -/
theorem conj_conj (x : ZOmega) : conj (conj x) = x := by
  ext <;> simp

/-- Complex conjugation preserves divisibility. -/
theorem conj_dvd_conj {x y : ZOmega} (h : x ∣ y) : conj x ∣ conj y := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨conj k, conj_mul x k⟩

/-- The field norm preserves divisibility. -/
theorem fieldNorm_dvd_fieldNorm {x y : ZOmega} (h : x ∣ y) : fieldNorm x ∣ fieldNorm y := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨fieldNorm k, fieldNorm_mul x k⟩

/-- The factorization `r⁴ + 1 = (r - ω)(r + ω³)(r + ω)(r - ω³)` in `ℤ[ω]`. -/
theorem intCast_pow_four_add_one (r : ℤ) :
    ((r ^ 4 + 1 : ℤ) : ZOmega) =
      ⟨r, -1, 0, 0⟩ * ⟨r, 0, 0, 1⟩ * ⟨r, 1, 0, 0⟩ * ⟨r, 0, 0, -1⟩ := by
  rw [show ((r ^ 4 + 1 : ℤ) : ZOmega) = ⟨r ^ 4 + 1, 0, 0, 0⟩ from rfl]
  ext <;> simp <;> ring

/-- If `α` divides its complex conjugate and divides `f = r + bω + dω³` with `b + d = ±1`,
then it divides `f - f† = (b + d)(ω + ω³)`, so its field norm divides `4`. -/
theorem fieldNorm_dvd_four_of_dvd_conj {α : ZOmega} (hα : α ∣ conj α) {r b d : ℤ}
    (hbd : (b + d) ^ 2 = 1) (h : α ∣ ⟨r, b, 0, d⟩) : fieldNorm α ∣ 4 := by
  have h1 : α ∣ (⟨r, b, 0, d⟩ : ZOmega) - conj ⟨r, b, 0, d⟩ :=
    dvd_sub h (hα.trans (conj_dvd_conj h))
  have h2 : fieldNorm ((⟨r, b, 0, d⟩ : ZOmega) - conj ⟨r, b, 0, d⟩) = 4 := by
    simp only [fieldNorm, sub_a, sub_b, sub_c, sub_d, conj_a, conj_b, conj_c, conj_d]
    linear_combination (4 * ((b + d) ^ 2 + 1)) * hbd
  exact h2 ▸ fieldNorm_dvd_fieldNorm h1

/-- An irreducible `α ∈ ℤ[ω]` that divides its complex conjugate and some `r⁴ + 1`, `r ∈ ℤ`,
has field norm dividing `4`: being prime, it divides a factor `r - ω^j`, `j` odd, hence also
its conjugate `r - ω^{-j}`, hence their difference `±(ω + ω³)`. -/
theorem fieldNorm_dvd_four_of_irreducible {α : ZOmega} (hirr : Irreducible α)
    (hα : α ∣ conj α) {r : ℤ} (h : α ∣ ((r ^ 4 + 1 : ℤ) : ZOmega)) : fieldNorm α ∣ 4 := by
  rw [intCast_pow_four_add_one] at h
  rcases dvd_or_dvd_of_irreducible hirr h with h | h
  · rcases dvd_or_dvd_of_irreducible hirr h with h | h
    · rcases dvd_or_dvd_of_irreducible hirr h with h | h
      · exact fieldNorm_dvd_four_of_dvd_conj hα (by norm_num) h
      · exact fieldNorm_dvd_four_of_dvd_conj hα (by norm_num) h
    · exact fieldNorm_dvd_four_of_dvd_conj hα (by norm_num) h
  · exact fieldNorm_dvd_four_of_dvd_conj hα (by norm_num) h

/-- A prime `p ≡ 1 (mod 8)` does not divide `4`. -/
theorem not_natCast_dvd_four {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1) : ¬ (p : ℤ) ∣ 4 := by
  intro h
  have h4 : p ≤ 4 := Nat.le_of_dvd (by norm_num) (by exact_mod_cast h)
  exact hp.ne_one (by omega)

/-- An element `α` of prime field norm `p ≡ 1 (mod 8)` does not divide its complex
conjugate: `p` is unramified in `ℤ[ω]`. -/
theorem not_dvd_conj_of_fieldNorm_prime {α : ZOmega} {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1)
    (h : fieldNorm α = p) : ¬ α ∣ conj α := by
  intro hc
  obtain ⟨r, hr⟩ := exists_dvd_pow_four_add_one hp h8
  have hαp : α ∣ ((p : ℤ) : ZOmega) := by
    rw [← h]
    exact dvd_fieldNorm α
  have h4 := fieldNorm_dvd_four_of_irreducible (irreducible_of_fieldNorm_prime hp h) hc
    (hαp.trans (map_dvd (Int.castRingHom ZOmega) hr))
  rw [h] at h4
  exact not_natCast_dvd_four hp h8 h4

/-- An element `a + b√2` of `ℤ[√2]` is fixed by complex conjugation. -/
theorem conj_ofRI_real (a b : ℤ) : conj (ofRI a b 0 0) = ofRI a b 0 0 := by
  ext <;> simp [ofRI]

/-- If `a² - 2b² = p` is a prime `≡ 1 (mod 8)`, then `a + b√2` has a divisor of field norm `p`
in `ℤ[ω]`. -/
theorem exists_dvd_fieldNorm_eq_prime {a b : ℤ} {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1)
    (hN : a ^ 2 - 2 * b ^ 2 = p) :
    ∃ α : ZOmega, α ∣ ofRI a b 0 0 ∧ fieldNorm α = p := by
  obtain ⟨r, hr⟩ := exists_dvd_pow_four_add_one hp h8
  have hNξ : fieldNorm (ofRI a b 0 0) = (p : ℤ) ^ 2 := by rw [fieldNorm_ofRI, hN]
  have hξp : ofRI a b 0 0 ∣ ((p : ℤ) : ZOmega) := by
    refine ⟨ofRI a (-b) 0 0, ?_⟩
    rw [← hN, show ((a ^ 2 - 2 * b ^ 2 : ℤ) : ZOmega) = ⟨a ^ 2 - 2 * b ^ 2, 0, 0, 0⟩ from rfl]
    ext <;> simp [ofRI] <;> ring
  have hred : ¬ Irreducible (ofRI a b 0 0) := fun hirr => by
    have h4 := fieldNorm_dvd_four_of_irreducible hirr (by rw [conj_ofRI_real])
      (hξp.trans (map_dvd (Int.castRingHom ZOmega) hr))
    rw [hNξ] at h4
    exact not_natCast_dvd_four hp h8 ((dvd_pow_self (p : ℤ) two_ne_zero).trans h4)
  simp only [irreducible_iff, isUnit_iff_fieldNorm_eq_one, hNξ] at hred
  push Not at hred
  have hp1 : (p : ℤ) ^ 2 ≠ 1 := by
    have : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith
  obtain ⟨α, β, hαβ, hα, hβ⟩ := hred hp1
  refine ⟨α, ⟨β, hαβ⟩, ?_⟩
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (fieldNorm_nonneg α)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (fieldNorm_nonneg β)
  have hmn : m * n = p ^ 2 := by
    have := congrArg fieldNorm hαβ
    rw [fieldNorm_mul, hNξ, hm, hn] at this
    exact_mod_cast this.symm
  rw [hm] at hα ⊢
  rw [hn] at hβ
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro n hmn)
  interval_cases k
  · simp at hα
  · simp
  · have hn1 : n = 1 :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (hmn.trans (mul_one _).symm)
    simp [hn1] at hβ

/-- **The norm equation for primes** (Ross–Selinger, Appendix C). If `ξ = a + b√2 ∈ ℤ[√2]` is
totally positive (`a > 0` and `a² - 2b² > 0`) and its norm `a² - 2b²` is a rational prime
`p ≡ 1 (mod 8)`, then `ξ = |t|²` for some `t ∈ ℤ[ω]`. -/
theorem exists_normSq_eq_of_norm_prime {a b : ℤ} {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1)
    (hN : a ^ 2 - 2 * b ^ 2 = p) (ha : 0 < a) :
    ∃ t : ZOmega, normSq t = ofRI a b 0 0 := by
  obtain ⟨α, ⟨β, hβ⟩, hα⟩ := exists_dvd_fieldNorm_eq_prime hp h8 hN
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨γ, hγ⟩ : conj α ∣ β := by
    have hdvd : conj α ∣ α * β := by
      rw [← hβ, ← conj_ofRI_real]
      exact conj_dvd_conj (Dvd.intro β hβ.symm)
    refine (dvd_or_dvd_of_irreducible
      (irreducible_of_fieldNorm_prime hp ((fieldNorm_conj α).trans hα)) hdvd).resolve_left
      fun h => not_dvd_conj_of_fieldNorm_prime hp h8 hα ?_
    simpa only [conj_conj] using conj_dvd_conj h
  have hξ : ofRI a b 0 0 = normSq α * γ := by rw [hβ, hγ, normSq, mul_assoc]
  have hn0 : toC (normSq α) ≠ 0 := by
    intro h0
    have := congrArg fieldNorm (toC_eq_zero h0)
    rw [normSq, fieldNorm_mul, fieldNorm_conj, hα, fieldNorm_zero] at this
    exact hp0 (mul_self_eq_zero.mp this)
  have hγr : conj γ = γ := by
    apply toC_injective
    refine mul_left_cancel₀ hn0 ?_
    have hcn : conj (normSq α) = normSq α := by rw [normSq, conj_mul, conj_conj, mul_comm]
    rw [← toC_mul, ← toC_mul, ← hξ, ← hcn, ← conj_mul, ← hξ, conj_ofRI_real]
  obtain ⟨c, d, rfl⟩ : ∃ c d : ℤ, γ = ofRI c d 0 0 := by
    have h2 := congrArg ZOmega.c hγr
    have h3 := congrArg ZOmega.d hγr
    simp only [conj_c, conj_d] at h2 h3
    exact ⟨γ.a, γ.b, by ext <;> simp [ofRI] <;> omega⟩
  obtain ⟨A, B, hAB, hA0, hAp⟩ : ∃ A B : ℤ, normSq α = ofRI A B 0 0 ∧ 0 ≤ A ∧
      A ^ 2 - 2 * B ^ 2 = p :=
    ⟨_, _, by rw [normSq_eq]; ext <;> simp [ofRI], by positivity, hα⟩
  have h1 : a = A * c + 2 * B * d := by
    have := congrArg ZOmega.a (hξ.trans (congrArg (· * ofRI c d 0 0) hAB))
    simp [ofRI] at this
    linarith
  have h2 : b = A * d + B * c := by
    have := congrArg ZOmega.b (hξ.trans (congrArg (· * ofRI c d 0 0) hAB))
    simp [ofRI] at this
    linarith
  have hcd : c ^ 2 - 2 * d ^ 2 = 1 := by
    refine mul_left_cancel₀ hp0 ?_
    linear_combination (-(c ^ 2 - 2 * d ^ 2)) * hAp + hN - (a + (A * c + 2 * B * d)) * h1 +
      2 * (b + (A * d + B * c)) * h2
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hApos : 0 < A := by nlinarith [sq_nonneg B]
  have hc : 0 < c := by
    by_contra hc
    have hc' : c < 0 := lt_of_le_of_ne (not_lt.mp hc) (by rintro rfl; nlinarith [sq_nonneg d])
    have hprod : 0 < (A * c + 2 * B * d) * (A * c - 2 * B * d) := by
      have : (A * c + 2 * B * d) * (A * c - 2 * B * d) = A ^ 2 + 2 * d ^ 2 * p := by
        linear_combination A ^ 2 * hcd + 2 * d ^ 2 * hAp
      rw [this]
      positivity
    have hY := (pos_iff_pos_of_mul_pos hprod).mp (h1 ▸ ha)
    linarith [mul_neg_of_pos_of_neg hApos hc']
  obtain ⟨u, hu⟩ := exists_normSq_eq_of_norm_one hcd hc
  exact ⟨α * u, by rw [normSq_mul, hu, hξ]⟩

end ZOmega

end CliffordTExact
