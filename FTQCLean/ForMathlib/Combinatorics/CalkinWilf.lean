/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-!
# Stern's diatomic sequence and the Calkin–Wilf enumeration of the rationals

Stern's diatomic sequence is `s 0 = 0`, `s 1 = 1`, `s (2n) = s n`, `s (2n + 1) = s n + s (n + 1)`.
The pairs `(s n, s (n + 1))` for `n ≥ 1` form the **Calkin–Wilf tree**: `(1, 1)` is the root,
and `(a, b)` has children `(a, a + b)` (at `2n`) and `(a + b, b)` (at `2n + 1`).

* `CalkinWilf.coprime`: consecutive terms are coprime.
* `CalkinWilf.exists_pair`: every coprime pair of positive integers occurs (run the subtractive
  Euclidean algorithm backwards).
* `CalkinWilf.pair_injective`: every pair occurs only once.
* `CalkinWilf.existsUnique_rat` (**Calkin–Wilf**): every positive rational is
  `s n / s (n + 1)` for exactly one `n ≥ 1`, so `n ↦ s n / s (n + 1)` enumerates the positive
  rationals without repetition.

## References

* M. A. Stern, *Über eine zahlentheoretische Funktion*, J. Reine Angew. Math. 55 (1858).
* N. Calkin, H. S. Wilf, *Recounting the rationals*, Amer. Math. Monthly 107 (2000), 360–363.
-/

namespace CalkinWilf

/-- Stern's diatomic sequence. -/
def stern : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if h : (n + 2) % 2 = 0 then stern ((n + 2) / 2)
    else stern ((n + 2) / 2) + stern ((n + 2) / 2 + 1)
  decreasing_by all_goals omega

@[simp] theorem stern_zero : stern 0 = 0 := by simp [stern]

@[simp] theorem stern_one : stern 1 = 1 := by simp [stern]

theorem stern_two_mul (n : ℕ) : stern (2 * n) = stern n := by
  rcases n with _ | n
  · simp
  rw [show 2 * (n + 1) = 2 * n + 2 by ring, stern]
  simp only [show (2 * n + 2) % 2 = 0 by omega, ↓reduceDIte]
  congr 1
  omega

theorem stern_two_mul_add_one (n : ℕ) : stern (2 * n + 1) = stern n + stern (n + 1) := by
  rcases n with _ | n
  · simp
  rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, stern]
  simp only [show ¬(2 * n + 1 + 2) % 2 = 0 by omega, ↓reduceDIte]
  rw [show (2 * n + 1 + 2) / 2 = n + 1 by omega]

@[simp] theorem stern_two : stern 2 = 1 := by simpa using stern_two_mul 1

theorem stern_pos : ∀ n, 1 ≤ n → 0 < stern n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [stern_two_mul]
      exact ih k (by omega) (by omega)
    · rw [stern_two_mul_add_one]
      rcases k with _ | k
      · simp
      have := ih (k + 1) (by omega) (by omega)
      omega

/-- **Consecutive terms of Stern's sequence are coprime.** -/
theorem coprime : ∀ n, Nat.Coprime (stern n) (stern (n + 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [stern_two_mul, stern_two_mul_add_one]
      rcases k with _ | k
      · simp
      have := ih (k + 1) (by omega)
      exact Nat.coprime_self_add_right.2 this
    · rw [stern_two_mul_add_one, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, stern_two_mul]
      exact Nat.coprime_add_self_left.2 (ih k (by omega))

/-- **Every coprime pair of positive integers is a pair of consecutive Stern numbers.** -/
theorem exists_pair : ∀ s a b : ℕ, a + b = s → 0 < a → 0 < b → Nat.Coprime a b →
    ∃ n, 1 ≤ n ∧ stern n = a ∧ stern (n + 1) = b := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b hs ha hb hab
    rcases lt_trichotomy a b with h | rfl | h
    · obtain ⟨m, hm, h1, h2⟩ := ih (a + (b - a)) (by omega) a (b - a) rfl ha (by omega)
        (by
          have : Nat.Coprime a (b - a + a) := by rwa [Nat.sub_add_cancel h.le]
          exact Nat.coprime_add_self_right.1 this)
      refine ⟨2 * m, by omega, by rw [stern_two_mul, h1], ?_⟩
      rw [stern_two_mul_add_one, h1, h2]
      omega
    · have : a = 1 := by simpa using hab
      exact ⟨1, le_rfl, by simp [this], by simp [this]⟩
    · obtain ⟨m, hm, h1, h2⟩ := ih ((a - b) + b) (by omega) (a - b) b rfl (by omega) hb
        (by
          have : Nat.Coprime (a - b + b) b := by rwa [Nat.sub_add_cancel h.le]
          exact Nat.coprime_add_self_left.1 this)
      refine ⟨2 * m + 1, by omega, ?_, ?_⟩
      · rw [stern_two_mul_add_one, h1, h2]
        omega
      · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, stern_two_mul, h2]

/-- **Each pair occurs only once** in the Calkin–Wilf tree. -/
theorem pair_injective : ∀ n m, 1 ≤ n → 1 ≤ m → stern n = stern m →
    stern (n + 1) = stern (m + 1) → n = m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hn hm h1 h2
    -- the shape of `n` is determined by comparing `stern n` with `stern (n + 1)`
    have shape : ∀ k, 1 ≤ k →
        (k = 1 ∧ stern k = stern (k + 1)) ∨
        (∃ j, 1 ≤ j ∧ k = 2 * j ∧ stern k < stern (k + 1) ∧ stern j = stern k ∧
          stern (j + 1) = stern (k + 1) - stern k) ∨
        (∃ j, 1 ≤ j ∧ k = 2 * j + 1 ∧ stern (k + 1) < stern k ∧ stern j = stern k - stern (k + 1)
          ∧ stern (j + 1) = stern (k + 1)) := by
      intro k hk
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
      · right; left
        have hj := stern_pos (j + 1) (by omega)
        have e1 := stern_two_mul j
        have e2 := stern_two_mul_add_one j
        refine ⟨j, by omega, rfl, ?_, e1.symm, ?_⟩ <;> omega
      · rcases j with _ | j
        · left; simp
        right; right
        have hj := stern_pos (j + 1 + 1) (by omega)
        have hj0 := stern_pos (j + 1) (by omega)
        have e1 := stern_two_mul_add_one (j + 1)
        have e2 : stern (2 * (j + 1) + 1 + 1) = stern (j + 1 + 1) := by
          rw [show 2 * (j + 1) + 1 + 1 = 2 * (j + 1 + 1) by ring, stern_two_mul]
        refine ⟨j + 1, by omega, rfl, ?_, ?_, ?_⟩ <;> omega
    rcases shape n hn with ⟨rfl, hn1⟩ | ⟨j, hj, rfl, hlt, hj1, hj2⟩ | ⟨j, hj, rfl, hlt, hj1, hj2⟩
    · rcases shape m hm with ⟨rfl, -⟩ | ⟨-, -, -, hlt', -⟩ | ⟨-, -, -, hlt', -⟩
      · rfl
      · omega
      · omega
    · rcases shape m hm with ⟨-, hm1⟩ | ⟨j', hj', rfl, -, hj1', hj2'⟩ | ⟨-, -, -, hlt', -⟩
      · omega
      · rw [ih j (by omega) j' hj hj' (by omega) (by omega)]
      · omega
    · rcases shape m hm with ⟨-, hm1⟩ | ⟨-, -, -, hlt', -⟩ | ⟨j', hj', rfl, -, hj1', hj2'⟩
      · omega
      · omega
      · rw [ih j (by omega) j' hj hj' (by omega) (by omega)]

/-- **Calkin–Wilf**: every positive rational is `s n / s (n + 1)` for exactly one `n ≥ 1`. -/
theorem existsUnique_rat (q : ℚ) (hq : 0 < q) :
    ∃! n, 1 ≤ n ∧ (stern n : ℚ) / stern (n + 1) = q := by
  have hnum : 0 < q.num := Rat.num_pos.2 hq
  obtain ⟨n, hn, h1, h2⟩ := exists_pair _ q.num.toNat q.den rfl (by omega) q.den_pos
    (by
      have : q.num.toNat = q.num.natAbs := by omega
      exact this ▸ q.reduced)
  refine ⟨n, ⟨hn, ?_⟩, ?_⟩
  · rw [h1, h2]
    have : ((q.num.toNat : ℕ) : ℚ) = q.num := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum.le]
    rw [this, Rat.num_div_den]
  · rintro m ⟨hm, hmq⟩
    have key : ∀ k, 1 ≤ k → ((stern k : ℤ) : ℚ) / ((stern (k + 1) : ℤ) : ℚ) = q →
        (stern k : ℤ) = q.num ∧ (stern (k + 1) : ℤ) = q.den := by
      intro k hk hkq
      have hpos : (0 : ℤ) < stern (k + 1) := by exact_mod_cast stern_pos (k + 1) (by omega)
      have hcop : Nat.Coprime (stern k : ℤ).natAbs (stern (k + 1) : ℤ).natAbs := by
        simpa using coprime k
      refine Rat.div_int_inj hpos (by exact_mod_cast q.den_pos) hcop q.reduced ?_
      rw [hkq, Int.cast_natCast, Rat.num_div_den]
    have hm' := key m hm (by simpa using hmq)
    have hn' := key n hn (by
      simp only [Int.cast_natCast, h1, h2]
      have : ((q.num.toNat : ℕ) : ℚ) = q.num := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum.le]
      rw [this, Rat.num_div_den])
    exact pair_injective m n hm hn (by omega) (by omega)

end CalkinWilf
