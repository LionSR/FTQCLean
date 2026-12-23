/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.TrialBounds

/-!
# An integer polynomial solving the table recurrence

At or above the cutoff every lower argument plus one is at
most three quarters of the current argument plus one. A fixed
power absorbs the full branching factor.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

open scoped Matrix.Norms.L2Operator
open SolovayKitaev

variable {d n j k a b c m : ℕ} {Γ : Type}

local notation "N" => Fin d
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ

theorem absorbs (c i n : ℕ) (h : 4 * i ≤ 3 * n) :
    c * i ^ (3 * c) ≤ n ^ (3 * c) := by
  have he : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
  have hp : 3 ^ (3 * c) * c ≤ 4 ^ (3 * c) := by
    rw [pow_mul, pow_mul]
    refine (Nat.mul_le_mul_left _ he).trans ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ (3 * c))
  rw [← mul_assoc, ← mul_pow]
  refine (Nat.mul_le_mul_right _ hp).trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left h _

namespace Data

variable (q : Data Γ d)

def fan := (d - 1) * (4 * (3 * q.b))

def baseline := q.base.flatten.length + 1

def limit (n : ℕ) := q.baseline * (n + 1) ^ (3 * q.fan)

theorem limit_mono : Monotone q.limit := by
  intro m n h
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)

theorem child_limit (h : 4 * (j + 1) ≤ 3 * (n + 1)) :
    (d - 1) * (4 * (3 * q.b * q.limit j)) ≤ q.limit n := by
  have he := Nat.mul_le_mul_left q.baseline (absorbs q.fan _ _ h)
  unfold limit
  refine le_trans (le_of_eq ?_) he
  unfold fan
  ring

theorem short_base (n : ℕ) : Short q.base (q.limit n) := by
  intro w hw
  have ha : w.length ≤ q.base.flatten.length := by
    obtain ⟨l, r, hr⟩ := List.append_of_mem hw
    rw [hr, List.flatten_append, List.flatten_cons, List.length_append, List.length_append]
    omega
  have hz := q.limit_mono (Nat.zero_le n)
  apply le_trans _ hz
  rw [limit, zero_add, one_pow, mul_one, baseline]
  exact ha.trans (Nat.le_succ _)

end Data

end

end FTQCLean.AharonovBenOr.FinitePrecision
