/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Root

/-!
# Recovering the next binary digit by an exact comparison

Equality at the midpoint rounds toward the upper interval. This
case also covers terminating dyadic expansions.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

variable {x : ℝ}

def trunc (x : ℝ) (k : ℕ) : ℕ := ⌊(2 : ℝ) ^ k * x⌋₊

def middle (j k : ℕ) : ℝ := ((2 * j + 1 : ℕ) : ℝ) / 2 ^ (k + 1)

theorem middle_error (hx : 0 ≤ x) (k : ℕ) :
    |middle (trunc x k) k - x| < (1 / 2 : ℝ) ^ k := by
  have h := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ k * x by positivity)
  have hh := Nat.lt_floor_add_one ((2 : ℝ) ^ k * x)
  simp only [middle, trunc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    pow_succ, one_div, inv_pow, abs_lt]
  constructor <;> field_simp <;> linarith

theorem trunc_succ (hx : 0 ≤ x) (k : ℕ) :
    Nat.bit (decide (middle (trunc x k) k ≤ x)) (trunc x k) = trunc x (k + 1) := by
  have h := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ k * x by positivity)
  have hh := Nat.lt_floor_add_one ((2 : ℝ) ^ k * x)
  let j := trunc x k
  have hl : (j : ℝ) ≤ 2 ^ k * x := h
  have hu : 2 ^ k * x < (j : ℝ) + 1 := hh
  change Nat.bit (decide (middle j k ≤ x)) j = _
  by_cases he : middle j k ≤ x
  · rw [decide_eq_true he, Nat.bit_true]
    rw [middle, div_le_iff₀ (by positivity)] at he
    push_cast at he
    symm
    unfold trunc
    apply (Nat.floor_eq_iff (by positivity)).mpr
    push_cast
    rw [pow_succ] at he ⊢
    constructor <;> linarith
  rw [decide_eq_false he, Nat.bit_false]
  rw [not_le, middle, lt_div_iff₀ (by positivity)] at he
  push_cast at he
  symm
  unfold trunc
  apply (Nat.floor_eq_iff (by positivity)).mpr
  push_cast
  rw [pow_succ] at he ⊢
  constructor <;> linarith

theorem trunc_size (hx : x ≤ 1) (k : ℕ) : (trunc x k).size ≤ k + 1 := by
  rw [Nat.size_le]
  have h : trunc x k ≤ 2 ^ k := by
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_of_le_one_right (by positivity) hx
  exact h.trans_lt (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _))

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
