/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Lamé's theorem: the complexity of Euclid's algorithm

`Lame.steps a b` is the number of division steps Euclid's algorithm performs on `(a, b)`:
`(a, b) ↦ (b, a mod b)` until the second entry vanishes.

* `Lame.fib_le`: **Lamé's theorem** — if `0 < b < a` and Euclid takes `k` steps, then
  `F_{k+1} ≤ b` and `F_{k+2} ≤ a`;
* `Lame.steps_fib`: consecutive Fibonacci numbers are the worst case,
  `steps F_{k+2} F_{k+1} = k`;
* `Lame.goldenRatio_pow_le`: hence `φ ^ (k - 1) ≤ b`, i.e. `k ≤ 1 + log_φ b` — Euclid's
  algorithm takes `O(log b)` steps.
-/

open Real

namespace Lame

/-- Number of division steps of Euclid's algorithm. -/
def steps (a b : ℕ) : ℕ :=
  if h : b = 0 then 0 else 1 + steps b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

theorem steps_zero (a : ℕ) : steps a 0 = 0 := by
  rw [steps]; simp

theorem steps_pos {a b : ℕ} (hb : b ≠ 0) : steps a b = 1 + steps b (a % b) := by
  rw [steps]; simp [hb]

/-- **Lamé's theorem.** -/
theorem fib_le (b : ℕ) : ∀ a, 0 < b → b < a →
    Nat.fib (steps a b + 1) ≤ b ∧ Nat.fib (steps a b + 2) ≤ a := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a hb hba
    rw [steps_pos hb.ne']
    set r := a % b with hr
    have hrb : r < b := Nat.mod_lt _ hb
    have hdiv : b * (a / b) + r = a := Nat.div_add_mod a b
    have hq : 1 ≤ a / b := (Nat.one_le_div_iff hb).mpr hba.le
    by_cases hr0 : r = 0
    · rw [hr0, steps_zero]
      refine ⟨by simp; omega, ?_⟩
      have : 2 ≤ a / b := by
        by_contra h
        have : a / b = 1 := by omega
        rw [this, hr0] at hdiv; omega
      simp only [Nat.fib_add_two, Nat.fib_one, Nat.fib_zero, zero_add, add_zero]
      nlinarith
    · obtain ⟨h1, h2⟩ := ih r hrb b (Nat.pos_of_ne_zero hr0) hrb
      refine ⟨by rw [add_comm 1, add_assoc]; exact h2, ?_⟩
      rw [show 1 + steps b r + 2 = steps b r + 1 + 2 by ring, Nat.fib_add_two,
        show steps b r + 1 + 1 = steps b r + 2 by ring]
      nlinarith

/-- **Consecutive Fibonacci numbers are the worst case.** -/
theorem steps_fib (k : ℕ) (hk : 1 ≤ k) : steps (Nat.fib (k + 2)) (Nat.fib (k + 1)) = k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [steps_pos (by simp)]
    simp [Nat.fib_add_two, steps_zero]
  | succ k hk ih =>
    have hpos : Nat.fib (k + 2) ≠ 0 := (Nat.fib_pos.mpr (by omega)).ne'
    rw [steps_pos hpos]
    have hlt : Nat.fib (k + 1) < Nat.fib (k + 2) := Nat.fib_lt_fib_succ (by omega)
    have hmod : Nat.fib (k + 1 + 2) % Nat.fib (k + 1 + 1) = Nat.fib (k + 1) := by
      rw [Nat.fib_add_two, show k + 1 + 1 = k + 2 by ring, Nat.add_mod_right,
        Nat.mod_eq_of_lt hlt]
    rw [show k + 1 + 1 = k + 2 by ring] at hmod ⊢
    rw [hmod, ih]
    ring

theorem goldenRatio_pow_le_fib (n : ℕ) : goldenRatio ^ n ≤ Nat.fib (n + 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp
    | 1 =>
      simp only [pow_one, Nat.fib_add_two, Nat.fib_one, Nat.fib_zero, zero_add]
      have := goldenRatio_lt_two
      norm_num; linarith
    | n + 2 =>
      rw [Nat.fib_add_two, Nat.cast_add, pow_add, goldenRatio_sq]
      have h1 := ih n (by omega)
      have h2 := ih (n + 1) (by omega)
      rw [show n + 1 + 2 = n + 3 by ring, pow_succ] at h2
      rw [show n + 2 + 1 = n + 3 by ring]
      nlinarith [h1, h2]

/-- **Euclid's algorithm takes `O(log b)` steps**: `φ ^ (k - 1) ≤ b`. -/
theorem goldenRatio_pow_le {a b : ℕ} (hb : 0 < b) (hba : b < a) :
    goldenRatio ^ (steps a b - 1) ≤ b := by
  have h := (fib_le b a hb hba).1
  have hk : 1 ≤ steps a b := by rw [steps_pos hb.ne']; omega
  have := goldenRatio_pow_le_fib (steps a b - 1)
  rw [show steps a b - 1 + 2 = steps a b + 1 by omega] at this
  exact this.trans (by exact_mod_cast h)

end Lame
