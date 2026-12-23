/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Variation

/-!
# Removing multiplicative constants in the printed resource estimate

For nontrivial error budgets and a logarithm of at least two, an
increased constant exponent absorbs both the coefficient and the
regularization of the logarithm. At argument one the bare positive
power would bound the duration of a nonempty circuit by zero.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace Entrance

theorem log_window {v : ℕ} (hv : 0 < v) (he : 0 < ε) (hb : ε ≤ 2)
    (hl : 2 ≤ Real.log (v / ε)) :
    0 ≤ logSize v ε ∧ logSize v ε ≤ 2 * Real.log (v / ε) := by
  have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have hp : (0 : ℝ) < min ε (1 / 2) := by positivity
  have h₁ : ε / 4 ≤ min ε (1 / 2) := le_min (by linarith) (by linarith)
  have h₂ := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) v)
    (by positivity : 0 < ε / 4) h₁
  rw [div_div_eq_mul_div, mul_div_right_comm] at h₂
  have hh := Real.log_le_log (by positivity) h₂
  rw [Real.log_mul (by positivity) (by norm_num), show (4 : ℝ) = 2 * 2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)] at hh
  constructor
  · exact Real.log_nonneg ((le_div_iff₀ hp).mpr (by linarith [min_le_right ε ((1 : ℝ) / 2)]))
  unfold logSize
  linarith [Real.log_two_lt_d9]

def Polylog.exponent (p : Polylog) : ℕ :=
  ⌈p.factor * (2 : ℝ) ^ p.degree⌉₊ + p.degree

theorem Polylog.exponent_pos (p : Polylog) : 0 < p.exponent :=
  Nat.add_pos_right _ p.degree_pos

theorem Polylog.plain (p : Polylog) {v : ℕ} (hv : 0 < v) (he : 0 < ε) (hb : ε ≤ 2)
    (hl : 2 ≤ Real.log (v / ε)) :
    p.cost v ε ≤ Real.log (v / ε) ^ p.exponent := by
  obtain ⟨hp, hu⟩ := log_window hv he hb hl
  have hlog : 0 ≤ Real.log (v / ε) := by linarith
  let n := ⌈p.factor * (2 : ℝ) ^ p.degree⌉₊
  have hn : p.factor * (2 : ℝ) ^ p.degree ≤ Real.log (v / ε) ^ n := by
    refine (Nat.le_ceil _).trans (le_trans ?_ (pow_le_pow_left₀ (by norm_num) hl n))
    change (n : ℝ) ≤ 2 ^ n
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  unfold Polylog.cost
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hu _) p.pos.le).trans ?_
  rw [mul_pow, ← mul_assoc, exponent, pow_add]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

theorem Budget.Holds.plain {U : Alphabet T} {I : Type} {n : ℕ}
    {u : Net G J A B} {z : Net U I C D} {Y : Budget}
    (h : Y.Holds u z n ε) (he : 0 < ε) (hb : ε ≤ 2)
    (hl : 2 ≤ Real.log (u.events.length / ε)) :
    (z.space : ℝ) ≤ n * Real.log (u.events.length / ε) ^ Y.space.exponent ∧
    (z.ticks : ℝ) ≤ u.ticks * Real.log (u.events.length / ε) ^ Y.time.exponent ∧
    (z.events.length : ℝ) ≤ u.events.length *
      Real.log (u.events.length / ε) ^ Y.size.exponent :=
  ⟨h.space.trans (mul_le_mul_of_nonneg_left (Y.space.plain u.events_pos he hb hl)
      (by positivity)),
    h.time.trans (mul_le_mul_of_nonneg_left (Y.time.plain u.events_pos he hb hl)
      (by positivity)),
    h.size.trans (mul_le_mul_of_nonneg_left (Y.size.plain u.events_pos he hb hl)
      (by positivity))⟩

theorem bare_time_zero (z : Net G J A B) (t : ℕ) (hd : 0 < d) :
    ¬ (z.ticks : ℝ) ≤ t * Real.log (1 / 1) ^ d := by
  have hp : (0 : ℝ) < z.ticks := by exact_mod_cast z.ticks_pos
  simpa [zero_pow hd.ne'] using hp.ne'

end Entrance

end

end FTQCLean.AharonovBenOr.LevelReduction
