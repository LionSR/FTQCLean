/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Finite
import Mathlib.Data.Nat.Size

/-!
# Binary descriptions of matrix numerators

Each bit is a Boolean field. The linear encoding overhead is
fixed. Precision indices remain unary and can serve as clocks.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

def binary (n : ℕ) := lists flag n.bits

theorem bools_size (l : Bits) : (lists flag l).length = 4 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [lists_cons, ih, List.length_cons]
    change 2 * 1 + _ + _ = _
    omega

theorem binary_length (n : ℕ) : (binary n).length = 4 * n.size + 1 := by
  rw [binary, bools_size, Nat.size_eq_bits_len]

theorem size_succ (n : ℕ) : (n + 1).size ≤ n.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self n
  omega

theorem size_add (m n : ℕ) : (m + n).size ≤ m.size + n.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have h₁ := (Nat.lt_size_self m).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right m.size n.size))
  have h₂ := (Nat.lt_size_self n).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left n.size m.size))
  omega

theorem size_mul (m n : ℕ) : (m * n).size ≤ m.size + n.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self m) (Nat.lt_size_self n)

theorem Fast.binary_bound {f : α → ℕ} (hf : Fast a binary f) :
    Bound (length a) fun i => (f i).size := by
  apply hf.size.mono
  intro i
  rw [binary_length]
  omega

theorem Fast.bits : Fast binary (lists flag) Nat.bits :=
  (Fast.identity binary).change_output fun _ => rfl

theorem Fast.binary_size : Fast binary unary Nat.size := by
  apply ((Fast.list_length _).comp Fast.bits).of_eq
  exact Nat.size_eq_bits_len

theorem Fast.bodd : Fast binary flag Nat.bodd := by
  apply (Fast₂.getD.comp ((Fast.head _).comp Fast.bits) (Fast.const false)).of_eq
  intro n
  rw [Nat.bodd_eq_bits_head]
  cases n.bits <;> rfl

theorem Fast.div2 : Fast binary binary (fun n => n / 2) := by
  apply ((Fast.tail _).comp Fast.bits).change_output
  intro n
  exact congrArg (lists flag) (Nat.div2_bits_eq_tail n).symm

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
