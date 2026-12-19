/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Synthesis.ZOmegaEuclid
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

-- SKEL unit=g15.sy_norm_prime size=M route=α ∣ r - ω^j and α ∣ r - ω^{-j} give p ∣ 4
/-- An element `α` of prime field norm `p ≡ 1 (mod 8)` does not divide its complex
conjugate: `p` is unramified in `ℤ[ω]`. -/
theorem not_dvd_conj_of_fieldNorm_prime {α : ZOmega} {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1)
    (h : fieldNorm α = p) : ¬ α ∣ conj α := by
  sorry

-- SKEL unit=g15.sy_norm_prime size=M route=ξ is reducible, else ξ ∣ ω^j - ω^{-j}
/-- If `a² - 2b² = p` is a prime `≡ 1 (mod 8)`, then `a + b√2` has a divisor of field norm `p`
in `ℤ[ω]`. -/
theorem exists_dvd_fieldNorm_eq_prime {a b : ℤ} {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1)
    (hN : a ^ 2 - 2 * b ^ 2 = p) :
    ∃ α : ZOmega, α ∣ ofRI a b 0 0 ∧ fieldNorm α = p := by
  sorry

-- SKEL unit=g15.sy_norm_prime size=L route=α α† ∣ ξ, quotient a totally positive unit
/-- **The norm equation for primes** (Ross–Selinger, Appendix C). If `ξ = a + b√2 ∈ ℤ[√2]` is
totally positive (`a > 0` and `a² - 2b² > 0`) and its norm `a² - 2b²` is a rational prime
`p ≡ 1 (mod 8)`, then `ξ = |t|²` for some `t ∈ ℤ[ω]`. -/
theorem exists_normSq_eq_of_norm_prime {a b : ℤ} {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 1)
    (hN : a ^ 2 - 2 * b ^ 2 = p) (ha : 0 < a) :
    ∃ t : ZOmega, normSq t = ofRI a b 0 0 := by
  sorry

end ZOmega

end CliffordTExact
