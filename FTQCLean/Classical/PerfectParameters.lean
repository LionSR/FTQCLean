/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Lloyd
import FTQCLean.Classical.CoveringRadius

/-!
# Lengths of binary perfect codes with `e ≤ 3`

Let `C` be a binary code of length `n` whose Hamming balls of radius `e` partition the space
(`d(x, y) ≥ 2e + 1` for distinct codewords and every word is within `e` of a codeword). Then
`|C| · V(n, e) = 2ⁿ` (`LinearCode.PerfectParameters.card_mul_ball`), so the ball volume
`V(n, e) = Σ_{j ≤ e} C(n, j)` is a power of two.

* `e = 1`: `n + 1` is a power of two (`LinearCode.PerfectParameters.perfect_one`).
* `e = 2`: `n ∈ {2, 5}` (`LinearCode.PerfectParameters.perfect_two`). The sphere-packing
  condition alone allows `n = 90` (`1 + 90 + C(90, 2) = 2¹²`). Lloyd's theorem gives two integer
  zeros `w₁ ≠ w₂` of `L₂(w) = ((n - 2w + 1)² - (n - 1)) / 2`, so `w₁ + w₂ = n + 1` and
  `2 w₁ w₂ = V(n, 2)`; hence `w₁, w₂` are powers of two, and `(w₂ - w₁)² = w₁ + w₂ - 2` with
  `2 w₁ ≤ w₂` forces `w₂ ≤ 4`.
* `e = 3`: `n ∈ {3, 7, 23}` (`LinearCode.PerfectParameters.perfect_three`), by the sphere-packing
  condition alone: `6 V(n, 3) = (n + 1)(n² - n + 6)`, both factors divide `3 · 2ᵗ`, and if
  `16 ∣ n + 1` then `n² - n + 6 ≡ 8 (mod 16)` is at most `24`.

The lengths `2` and `5` (resp. `3` and `7`) are those of the trivial perfect codes (the zero code
and the repetition code); `23` is the length of the binary Golay code. So there is no nontrivial
binary perfect `2`-error-correcting code, and a nontrivial `3`-error-correcting one has the
parameters of the Golay code.

## References

* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 6, §10.
* J. H. van Lint, *Introduction to Coding Theory*, §7.2–7.4.
-/

open Finset

namespace LinearCode.PerfectParameters

open Lloyd

variable {ι : Type*} [Fintype ι] {C : Finset (ι → ZMod 2)} {e : ℕ}

/-- **The balls around a perfect code tile the space.** -/
theorem card_mul_ball (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * e + 1 ≤ hammingDist x y)
    (hcov : ∀ x, ∃ c ∈ C, hammingDist x c ≤ e) :
    #C * hammingBallCard 2 (Fintype.card ι) e = 2 ^ Fintype.card ι := by
  classical
  apply le_antisymm
  · have := ClassicalCode.card_biUnion_hammingBall (α := ZMod 2) hd
    rw [ZMod.card] at this
    rw [← this]
    exact (card_le_univ _).trans_eq (by simp)
  · have := ClassicalCode.sphere_covering_bound (C := C) (ρ := e) fun y => by
      obtain ⟨c, hc, h⟩ := hcov y
      exact ⟨c, by simpa using hc, h⟩
    simpa using this

theorem ball_dvd (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * e + 1 ≤ hammingDist x y)
    (hcov : ∀ x, ∃ c ∈ C, hammingDist x c ≤ e) :
    hammingBallCard 2 (Fintype.card ι) e ∣ 2 ^ Fintype.card ι :=
  Dvd.intro_left _ (card_mul_ball hd hcov)

theorem eq_two_pow_of_dvd {a m : ℕ} (h : a ∣ 2 ^ m) : ∃ k, a = 2 ^ k := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h
  exact ⟨k, hk⟩

/-! ### `e = 1` -/

/-- **A binary perfect `1`-error-correcting code has length `2ʳ - 1`.** -/
theorem perfect_one (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ hammingDist x y)
    (hcov : ∀ x, ∃ c ∈ C, hammingDist x c ≤ 1) : ∃ r, Fintype.card ι + 1 = 2 ^ r := by
  have := ball_dvd (e := 1) hd hcov
  simp only [hammingBallCard, sum_range_succ, sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, pow_zero, pow_one, Nat.reduceSub, one_mul, zero_add] at this
  obtain ⟨r, hr⟩ := eq_two_pow_of_dvd this
  exact ⟨r, by omega⟩

/-! ### `e = 2` -/

theorem two_mul_ball_two (n : ℕ) : 2 * (hammingBallCard 2 n 2 : ℤ) = n ^ 2 + n + 2 := by
  have := two_mul_choose_two n
  simp only [hammingBallCard, sum_range_succ, sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.reduceSub, one_pow, one_mul, zero_add]
  push_cast
  linear_combination this

/-- The arithmetic core: two powers of two `x < y` with `(y - x)² = x + y - 2` have
`x + y ≤ 6`. -/
theorem add_le_six {x y a b : ℕ} (hx : x = 2 ^ a) (hy : y = 2 ^ b) (hab : a ≤ b) (hne : x ≠ y)
    (h : ((y : ℤ) - x) ^ 2 = x + y - 2) : x + y ≤ 6 := by
  have hdvd : x ∣ y := hx ▸ hy ▸ Nat.pow_dvd_pow 2 hab
  obtain ⟨k, hk⟩ := hdvd
  have hx1 : 1 ≤ x := hx ▸ Nat.one_le_two_pow
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hk
    exact absurd hk (hy ▸ (Nat.two_pow_pos b).ne')
  have hk1 : k ≠ 1 := by
    rintro rfl
    exact hne (by rw [hk, mul_one])
  have h2 : 2 * x ≤ y := by
    rw [hk]
    have : 2 ≤ k := by omega
    nlinarith
  have hx1' : (1 : ℤ) ≤ x := by exact_mod_cast hx1
  have h2' : 2 * (x : ℤ) ≤ y := by exact_mod_cast h2
  have : (y : ℤ) ≤ 4 := by nlinarith
  have : (x : ℤ) + y ≤ 6 := by nlinarith
  exact_mod_cast this

/-- **A binary perfect `2`-error-correcting code has length `≤ 5`** (Lloyd's theorem). -/
theorem le_five_of_perfect_two (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 5 ≤ hammingDist x y)
    (hcov : ∀ x, ∃ c ∈ C, hammingDist x c ≤ 2) (hn : 2 ≤ Fintype.card ι) :
    Fintype.card ι ≤ 5 := by
  classical
  obtain ⟨W, hW, hWr⟩ := lloyd (e := 2) hd hcov hn
  obtain ⟨w₁, w₂, hne, rfl⟩ := card_eq_two.1 hW
  obtain ⟨-, hn₁, hL₁⟩ := hWr w₁ (by simp)
  obtain ⟨-, hn₂, hL₂⟩ := hWr w₂ (by simp)
  have e₁ := two_mul_lloydPoly_two hn₁
  have e₂ := two_mul_lloydPoly_two hn₂
  rw [hL₁, mul_zero] at e₁
  rw [hL₂, mul_zero] at e₂
  set n := Fintype.card ι with hn_def
  have hne' : (w₁ : ℤ) ≠ w₂ := by exact_mod_cast hne
  -- the two zeros are symmetric about `(n + 1) / 2`
  have hsum : (w₁ : ℤ) + w₂ = n + 1 := by
    have : (2 * ((w₂ : ℤ) - w₁)) * (2 * (n + 1) - 2 * w₁ - 2 * w₂) = 0 := by
      linear_combination e₂ - e₁
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (by linarith) hne'
    · linarith
  have hsq : ((w₂ : ℤ) - w₁) ^ 2 = n - 1 := by
    linear_combination -e₁ + (w₁ + w₂ + n + 1 - 4 * w₁) * hsum
  -- and their product is half the ball volume
  have hball := two_mul_ball_two n
  have hprod : ((2 * (w₁ * w₂) : ℕ) : ℤ) = hammingBallCard 2 n 2 := by
    push_cast
    have : 2 * (2 * ((w₁ : ℤ) * w₂)) = 2 * hammingBallCard 2 n 2 := by
      linear_combination (w₁ + w₂ + n + 1 : ℤ) * hsum - hsq - hball
    linarith
  have hprod' : 2 * (w₁ * w₂) = hammingBallCard 2 n 2 := by exact_mod_cast hprod
  have hdvd := ball_dvd (e := 2) hd hcov
  rw [← hn_def, ← hprod'] at hdvd
  obtain ⟨a, ha⟩ := eq_two_pow_of_dvd
    (dvd_trans (Dvd.intro (2 * w₂) (by ring) : w₁ ∣ 2 * (w₁ * w₂)) hdvd)
  obtain ⟨b, hb⟩ := eq_two_pow_of_dvd
    (dvd_trans (Dvd.intro (2 * w₁) (by ring) : w₂ ∣ 2 * (w₁ * w₂)) hdvd)
  have hsq' : ((w₂ : ℤ) - w₁) ^ 2 = w₁ + w₂ - 2 := by linarith
  have : w₁ + w₂ ≤ 6 := by
    rcases le_total a b with hab | hab
    · exact add_le_six ha hb hab hne hsq'
    · rw [add_comm]
      exact add_le_six hb ha hab (Ne.symm hne) (by linear_combination hsq')
  have : ((w₁ + w₂ : ℕ) : ℤ) ≤ 6 := by exact_mod_cast this
  push_cast at this
  omega

/-- **Binary perfect `2`-error-correcting codes are trivial:** their length is `2` (the zero
code) or `5` (the repetition code). -/
theorem perfect_two (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 5 ≤ hammingDist x y)
    (hcov : ∀ x, ∃ c ∈ C, hammingDist x c ≤ 2) (hn : 2 ≤ Fintype.card ι) :
    Fintype.card ι = 2 ∨ Fintype.card ι = 5 := by
  have h5 := le_five_of_perfect_two hd hcov hn
  have hdvd := ball_dvd (e := 2) hd hcov
  generalize Fintype.card ι = n at *
  interval_cases n
  · left; rfl
  · exact absurd hdvd (by decide)
  · exact absurd hdvd (by decide)
  · right; rfl

/-! ### `e = 3` -/

theorem six_mul_ball_three (m : ℕ) :
    6 * hammingBallCard 2 (m + 2) 3 = (m + 3) * ((m + 2) * (m + 1) + 6) := by
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 2
  have h3 := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 3
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, Nat.succ_eq_add_one,
    Nat.reduceAdd, Nat.reduceMul, Nat.sub_zero, mul_one] at h2 h3
  simp only [hammingBallCard, sum_range_succ, sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.reduceSub, one_pow, one_mul, zero_add]
  have e2 : m + 2 - 1 = m + 1 := by omega
  have e3 : m + 2 - 2 = m := by omega
  rw [e2, e3] at h3
  rw [e2] at h2
  nlinarith

/-- Divisors of `3 · 2ᵐ`. -/
theorem dvd_three_mul_two_pow {d m : ℕ} (h : d ∣ 3 * 2 ^ m) :
    ∃ b, d = 2 ^ b ∨ d = 3 * 2 ^ b := by
  obtain ⟨d₁, d₂, h₁, h₂, rfl⟩ := Nat.dvd_mul.1 h
  obtain ⟨b, rfl⟩ := eq_two_pow_of_dvd h₂
  rcases (Nat.dvd_prime Nat.prime_three).1 h₁ with rfl | rfl
  · exact ⟨b, Or.inl (one_mul _)⟩
  · exact ⟨b, Or.inr rfl⟩

/-- A number of the form `2ᵇ` or `3 · 2ᵇ` that exceeds `24` is divisible by `16`; one that
is not divisible by `16` is at most `24`. -/
theorem le_24_of_not_dvd {d b : ℕ} (h : d = 2 ^ b ∨ d = 3 * 2 ^ b) (h16 : ¬ 16 ∣ d) :
    d ≤ 24 := by
  by_cases hb : 4 ≤ b
  · exfalso
    apply h16
    have : 16 ∣ 2 ^ b := by
      rw [show 16 = 2 ^ 4 by rfl]
      exact Nat.pow_dvd_pow 2 hb
    rcases h with rfl | rfl
    · exact this
    · exact dvd_mul_of_dvd_right this 3
  · have : 2 ^ b ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rcases h with rfl | rfl <;> omega

/-- **A binary perfect `3`-error-correcting code has length `3`, `7` or `23`.** -/
theorem perfect_three (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 7 ≤ hammingDist x y)
    (hcov : ∀ x, ∃ c ∈ C, hammingDist x c ≤ 3) (hn : 3 ≤ Fintype.card ι) :
    Fintype.card ι = 3 ∨ Fintype.card ι = 7 ∨ Fintype.card ι = 23 := by
  have hdvd := ball_dvd (e := 3) hd hcov
  generalize Fintype.card ι = n at *
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨t, ht⟩ := eq_two_pow_of_dvd hdvd
  have hfac : (m + 3) * ((m + 2) * (m + 1) + 6) = 3 * 2 ^ (t + 1) := by
    rw [← six_mul_ball_three, ht, pow_succ]
    ring
  obtain ⟨a, ha⟩ := dvd_three_mul_two_pow (Dvd.intro _ hfac)
  obtain ⟨b, hb⟩ := dvd_three_mul_two_pow (Dvd.intro_left _ hfac)
  have hle : m + 3 ≤ 24 := by
    refine le_24_of_not_dvd ha fun h16 => ?_
    obtain ⟨k, hk⟩ := h16
    -- then `(m + 2)(m + 1) + 6 ≡ 8 (mod 16)` is at most `24`
    have hc : (m + 2) * (m + 1) + 6 = 16 * (16 * k * k - 3 * k) + 8 := by
      have : 3 * k ≤ 16 * k * k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp
        · nlinarith
      zify [this]
      have : (m : ℤ) = 16 * k - 3 := by omega
      rw [this]
      ring
    have := le_24_of_not_dvd hb (by omega)
    have : 13 ≤ m := by omega
    nlinarith
  have hdvd' := hdvd
  have hm : m ≤ 21 := by omega
  interval_cases m <;> first | omega | exact absurd hdvd' (by decide)

end LinearCode.PerfectParameters
