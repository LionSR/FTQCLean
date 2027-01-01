/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.MandatoryAnswer.Near
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor

/-!
# Executable risk and lifetime at perfect and seven-hole lengths

All arithmetic in the two pricing functions is rational or integer.
The real-valued decision problems allow arbitrary joint decoders
and every smaller physical length at the same payload.
-/

open IsLocalStochastic

namespace StabCode.Memory

/-- One-step price before saturation. Multiplication and division
avoid recursive Pascal expansion at large register sizes. -/
def nearStep (n : ℕ) (p : ℚ) : ℚ :=
  min ((↑(n * (n - 1) / 2 : ℕ) : ℚ) * p ^ 2) (n * p / 2)

/-- Minimum tolerable failure budget for `m` block-rounds. -/
def nearRisk (n m : ℕ) (p : ℚ) : ℚ := min 1 (m * nearStep n p)

/-- Largest possible number of block-rounds, for positive rate
and a target below one. Zero means that even one is impossible. -/
def nearLifetime (n : ℕ) (p ε : ℚ) := ⌊ε / nearStep n p⌋₊

variable {n r k : ℕ} {J B : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
  [DecidableEq B] {block : J → B} {p ε : ℚ}

theorem nearRisk_spec (hn : 40 ≤ n)
    (hr : 2 ^ r = 3 * n + 1 ∨ 2 ^ r = 3 * n + 8) (hk : k + r = n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (he : 0 ≤ ε) :
    (∃ m ≤ n, Stores m k block p ε) ↔ nearRisk n (Fintype.card J) p ≤ ε := by
  rw [within_near_iff hn hr hk (by exact_mod_cast hp) (by exact_mod_cast hp')
    (by exact_mod_cast he), ← Rat.cast_le (K := ℝ) (p := nearRisk _ _ _)]
  simp only [nearRisk, nearStep, pairPrice, Nat.choose_two_right, Rat.cast_min, Rat.cast_mul,
    Rat.cast_one, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]

theorem nearLifetime_spec (hn : 40 ≤ n)
    (hr : 2 ^ r = 3 * n + 1 ∨ 2 ^ r = 3 * n + 8) (hk : k + r = n)
    (hp : 0 < p) (hp' : p ≤ 1) (he : 0 ≤ ε) (he' : ε < 1) :
    (∃ m ≤ n, Stores m k block p ε) ↔ Fintype.card J ≤ nearLifetime n p ε := by
  have ht : 0 < nearStep n p := by
    have hc := Nat.choose_pos (show 2 ≤ n by omega)
    rw [Nat.choose_two_right] at hc
    unfold nearStep
    positivity
  rw [nearRisk_spec hn hr hk hp.le hp' he, nearLifetime, Nat.le_floor_iff (by positivity),
    le_div_iff₀ ht, nearRisk, min_le_iff, or_iff_right he'.not_ge]

end StabCode.Memory
