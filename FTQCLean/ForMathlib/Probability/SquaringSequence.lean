/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sequences that square at every step

A real sequence `a` with `a 0 ≤ t` whose every step squares the bound, `a j ≤ T → a (j + 1) ≤
K T ^ 2` (for `0 ≤ T` with `K T ≤ 1`), satisfies `a j ≤ (K t) ^ (2 ^ j) / K`: below the threshold
`K t ≤ 1` it decays doubly exponentially. This is the closed form of the iterates of
`q ↦ K q ^ 2` (`iterate_sq_eq` in `FTQCLean.ForMathlib.Probability.RateRecursion`) for a sequence
that is only dominated by them, as in the recursions of concatenated codes.

## Main statements

* `le_pow_two_pow_div_of_sq`: the doubly exponential bound.
-/

/-- **A sequence that squares at every step decays doubly exponentially.** If `0 < K`, `0 ≤ t`,
`K t ≤ 1`, `a 0 ≤ t`, and `a j ≤ T` implies `a (j + 1) ≤ K T ^ 2` whenever `0 ≤ T` and
`K T ≤ 1`, then `a j ≤ (K t) ^ (2 ^ j) / K` for every `j`. -/
theorem le_pow_two_pow_div_of_sq {a : ℕ → ℝ} {K t : ℝ} (hK : 0 < K) (ht : 0 ≤ t)
    (hKt : K * t ≤ 1) (h0 : a 0 ≤ t)
    (hs : ∀ j T, 0 ≤ T → K * T ≤ 1 → a j ≤ T → a (j + 1) ≤ K * T ^ 2) :
    ∀ j, a j ≤ (K * t) ^ (2 ^ j) / K
  | 0 => by rwa [pow_zero, pow_one, mul_div_cancel_left₀ _ hK.ne']
  | j + 1 => by
    have hKT : K * ((K * t) ^ (2 ^ j) / K) ≤ 1 := by
      rw [mul_div_cancel₀ _ hK.ne']
      exact pow_le_one₀ (by positivity) hKt
    refine (hs j _ (by positivity) hKT (le_pow_two_pow_div_of_sq hK ht hKt h0 hs j)).trans_eq ?_
    rw [pow_succ 2 j, pow_mul]
    field_simp
