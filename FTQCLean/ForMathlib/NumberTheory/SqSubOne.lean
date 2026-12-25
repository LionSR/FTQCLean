/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `t² - 1` is a prime power only for `t = 2, 3`

`t² - 1 = (t - 1)(t + 1)`. If it is a power of a prime `p`, both factors are powers of `p`, so `p`
divides their difference `2` once `t ≥ 3`. Then `t - 1` and `t + 1` are powers of `2` that differ
by `2`, which forces `t = 3`.

Consequence: `s⁸ - 1 = (s⁴)² - 1` is never a prime power for `s ≥ 2`. The Ramanujan Cayley graphs
of Lubotzky–Phillips–Sarnak and Morgenstern have degree `q + 1` with `q` a prime power, so none of
them has degree `s⁸` (`Nat.pow_eight_ne_succ_of_isPrimePow`). By Bertrand's postulate, every
window `[s⁸, 2 s⁸)` does contain a degree `p + 1` with `p` an odd prime
(`Nat.exists_odd_prime_succ_mem_pow_eight`).

## Main results

* `Nat.not_isPrimePow_sq_sub_one`: `t² - 1` is not a prime power for `t ≥ 4`.
* `Nat.pow_eight_ne_succ_of_isPrimePow`: `q + 1 ≠ s⁸` for every prime power `q` and `s ≥ 2`.
* `Nat.exists_odd_prime_succ_mem_pow_eight`: an odd prime `p` with `s⁸ ≤ p + 1 < 2 s⁸`.
-/

namespace Nat

/-- **`t² - 1` is not a prime power for `t ≥ 4`.** -/
theorem not_isPrimePow_sq_sub_one {t : ℕ} (ht : 4 ≤ t) : ¬ IsPrimePow (t ^ 2 - 1) := by
  rintro ⟨p, k, hp, -, hpk⟩
  have hp' : p.Prime := Nat.prime_iff.2 hp
  have hfac : t ^ 2 - 1 = (t - 1) * (t + 1) := by
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    have : (u + 1) ^ 2 = u * (u + 1 + 1) + 1 := by ring
    simp only [Nat.add_sub_cancel, this]
  have h1 : t - 1 ∣ p ^ k := ⟨t + 1, by rw [hpk, hfac]⟩
  have h2 : t + 1 ∣ p ^ k := ⟨t - 1, by rw [hpk, hfac, mul_comm]⟩
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp').1 h1
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp').1 h2
  -- of two powers of `p` the smaller divides the larger, so `t - 1` divides `2`
  have hij : i ≤ j := (Nat.pow_le_pow_iff_right hp'.one_lt).1 (by omega)
  have h := Nat.dvd_sub (hi ▸ hj ▸ pow_dvd_pow p hij : t - 1 ∣ t + 1) dvd_rfl
  have := Nat.le_of_dvd two_pos ((show t + 1 - (t - 1) = 2 by omega) ▸ h)
  omega

/-- **`s⁸ - 1` is not a prime power for `s ≥ 2`.** -/
theorem not_isPrimePow_pow_eight_sub_one {s : ℕ} (hs : 2 ≤ s) : ¬ IsPrimePow (s ^ 8 - 1) := by
  have h4 : 4 ≤ s ^ 4 :=
    calc 4 ≤ 2 ^ 4 := by norm_num
      _ ≤ s ^ 4 := Nat.pow_le_pow_left hs 4
  have e : s ^ 8 = (s ^ 4) ^ 2 := by ring
  rw [e]
  exact not_isPrimePow_sq_sub_one h4

/-- **No degree `q + 1` with `q` a prime power equals `s⁸`** (`s ≥ 2`). These are the degrees of
the Ramanujan Cayley graphs of Lubotzky–Phillips–Sarnak (`q` prime) and of Morgenstern. -/
theorem pow_eight_ne_succ_of_isPrimePow {s q : ℕ} (hs : 2 ≤ s) (hq : IsPrimePow q) :
    q + 1 ≠ s ^ 8 := by
  intro h
  apply not_isPrimePow_pow_eight_sub_one hs
  rw [← h, Nat.add_sub_cancel]
  exact hq

/-- **Degrees `p + 1` in the window `[s⁸, 2 s⁸)`** (Bertrand's postulate): for `s ≥ 2` there is an
odd prime `p` with `s⁸ ≤ p + 1 < 2 s⁸`. -/
theorem exists_odd_prime_succ_mem_pow_eight {s : ℕ} (hs : 2 ≤ s) :
    ∃ p, p.Prime ∧ Odd p ∧ s ^ 8 ≤ p + 1 ∧ p + 1 < 2 * s ^ 8 := by
  have h8 : 256 ≤ s ^ 8 :=
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ s ^ 8 := Nat.pow_le_pow_left hs 8
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (s ^ 8 - 1) (by omega)
  refine ⟨p, hp, hp.eq_two_or_odd'.resolve_left (by omega), by omega, by omega⟩

end Nat
