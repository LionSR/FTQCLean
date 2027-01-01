/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Tactic.Ring

/-!
# Reading base `n - 1` digits in base `n`

`spread n m` has the base-`n` digits equal to the base-`(n-1)` digits of `m`. The runs of Lake's
Gerrymandered pattern are indexed by `m` and start at multiples of `spread n m`.
-/

namespace LakeInf

/-- The number whose base-`n` digits are the base-`(n-1)` digits of `m`. -/
def spread (n : ℕ) : ℕ → ℕ
  | m => if h : 2 ≤ n - 1 ∧ 0 < m then m % (n - 1) + n * spread n (m / (n - 1)) else m
  decreasing_by exact Nat.div_lt_self h.2 h.1

variable {n : ℕ}

theorem spread_zero : spread n 0 = 0 := by
  rw [spread]; simp

theorem spread_eq (hn : 3 ≤ n) (m : ℕ) : spread n m = m % (n - 1) + n * spread n (m / (n - 1)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [spread_zero]
  · rw [spread]
    exact dite_eq_left (show 2 ≤ n - 1 ∧ 0 < m from ⟨by omega, hm⟩)

theorem spread_mul_add (hn : 3 ≤ n) (q : ℕ) {j : ℕ} (hj : j < n - 1) :
    spread n (q * (n - 1) + j) = j + n * spread n q := by
  rw [spread_eq hn]
  have h1 : (q * (n - 1) + j) % (n - 1) = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have h2 : (q * (n - 1) + j) / (n - 1) = q := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
  rw [h1, h2]

/-- Within a block of `n - 1` consecutive indices `spread` increases by one. -/
theorem spread_succ (hn : 3 ≤ n) {m : ℕ} (hm : (m + 1) % (n - 1) ≠ 0) :
    spread n (m + 1) = spread n m + 1 := by
  have hmod : (m + 1) % (n - 1) = (m % (n - 1) + 1) % (n - 1) := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n - 1 by omega)]
  have hlt := Nat.mod_lt m (show 0 < n - 1 by omega)
  have hm' : m % (n - 1) + 1 < n - 1 := by
    by_contra hc
    have h1 : m % (n - 1) + 1 = n - 1 := by omega
    rw [h1, Nat.mod_self] at hmod
    exact hm hmod
  have hdec : m = m / (n - 1) * (n - 1) + m % (n - 1) := (Nat.div_add_mod' m (n - 1)).symm
  conv_lhs => rw [hdec, add_assoc, spread_mul_add hn _ hm']
  conv_rhs => rw [hdec, spread_mul_add hn _ (Nat.mod_lt m (by omega))]
  ring

/-- `spread` is strictly increasing, by at least one. -/
theorem spread_lt_succ (hn : 3 ≤ n) (m : ℕ) : spread n m + 1 ≤ spread n (m + 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : (m + 1) % (n - 1) = 0
    · obtain ⟨q, hq⟩ : ∃ q, m + 1 = (q + 1) * (n - 1) := by
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm
        rcases k with _ | q
        · omega
        · exact ⟨q, by rw [hk]; ring⟩
      have hm1 : m = q * (n - 1) + (n - 2) := by
        have : (q + 1) * (n - 1) = q * (n - 1) + (n - 1) := by ring
        omega
      have h1 : spread n (m + 1) = n * spread n (q + 1) := by
        rw [hq, show (q + 1) * (n - 1) = (q + 1) * (n - 1) + 0 by ring,
          spread_mul_add hn _ (by omega)]
        ring
      have h2 : spread n m = (n - 2) + n * spread n q := by
        rw [hm1, spread_mul_add hn _ (by omega)]
      have hqm : q < m := by
        have : q * (n - 1) ≥ q := Nat.le_mul_of_pos_right q (by omega)
        omega
      have h3 := Nat.mul_le_mul_left n (ih q hqm)
      rw [h1, h2, mul_add, mul_one] at *
      omega
    · rw [spread_succ hn hm]

theorem spread_mono (hn : 3 ≤ n) {m m' : ℕ} (h : m ≤ m') : spread n m ≤ spread n m' := by
  induction m', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans ((Nat.le_succ _).trans (spread_lt_succ hn k))

/-- At the end of a block of `n - 1` indices `spread` jumps by at least two. -/
theorem spread_jump (hn : 4 ≤ n) {m : ℕ} (hm : (m + 1) % (n - 1) = 0) :
    spread n m + 2 ≤ spread n (m + 1) := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm
  rcases k with _ | q
  · omega
  have hq : m + 1 = (q + 1) * (n - 1) := by rw [hk]; ring
  have hm1 : m = q * (n - 1) + (n - 2) := by
    have : (q + 1) * (n - 1) = q * (n - 1) + (n - 1) := by ring
    omega
  have h1 : spread n (m + 1) = n * spread n (q + 1) := by
    rw [hq, show (q + 1) * (n - 1) = (q + 1) * (n - 1) + 0 by ring,
      spread_mul_add (by omega) _ (by omega)]
    ring
  have h2 : spread n m = (n - 2) + n * spread n q := by
    rw [hm1, spread_mul_add (by omega) _ (by omega)]
  have h3 := Nat.mul_le_mul_left n (spread_lt_succ (show 3 ≤ n by omega) q)
  rw [h1, h2]
  rw [mul_add, mul_one] at h3
  omega

/-- The high digit: `spread (j (n-1)^t + m) = j n^t + spread m` for `j < n - 1`,
`m < (n-1)^t`. -/
theorem spread_high (hn : 3 ≤ n) {j : ℕ} (hj : j < n - 1) :
    ∀ (t m : ℕ), m < (n - 1) ^ t → spread n (j * (n - 1) ^ t + m) = j * n ^ t + spread n m
  | 0, m, hm => by
    have : m = 0 := by simpa using hm
    subst this
    simp only [pow_zero, mul_one, add_zero, spread_zero]
    rw [show j = 0 * (n - 1) + j by ring, spread_mul_add hn 0 hj, spread_zero]
    ring
  | t + 1, m, hm => by
    have hdec : m = m / (n - 1) * (n - 1) + m % (n - 1) := (Nat.div_add_mod' m (n - 1)).symm
    have hq : m / (n - 1) < (n - 1) ^ t := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      calc m < (n - 1) ^ (t + 1) := hm
        _ = (n - 1) ^ t * (n - 1) := by ring
    have hr := Nat.mod_lt m (show 0 < n - 1 by omega)
    have key : j * (n - 1) ^ (t + 1) + m =
        (j * (n - 1) ^ t + m / (n - 1)) * (n - 1) + m % (n - 1) := by
      conv_lhs => rw [hdec]
      ring
    rw [key, spread_mul_add hn _ hr, spread_high hn hj t _ hq]
    conv_rhs => rw [hdec, spread_mul_add hn _ hr]
    ring

end LakeInf
