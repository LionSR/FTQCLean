/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Borrow

/-!
# Removing cancelling high bits from signed dyadics
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

theorem Fast₂.binary_sub : Fast₂ binary binary binary Nat.sub := by
  have h : Fast numerals binary Prod.fst := Fast.fst
  have hr : Bound (length numerals) (fun p => (borrowCode (borrow p)).length) := by
    apply (((Bound.const _ 12).mul h.binary_bound).add (Bound.const _ 13)).mono
    intro p
    have hs : (both flag flag (order p)).length = 4 := rfl
    rw [borrowCode, both, pair_length]
    simp only [borrow, hs]
    simp only [numerals, both, pair_length, binary_length]
    have hx := Nat.size_le_size (Nat.sub_le p.1 p.2)
    have hy := Nat.size_le_size (Nat.sub_le (p.1 - p.2) 1)
    omega
  have hh := Fast.columns_rec (F := borrow) columnSub_fast columnSub_spec hr
  exact Fast.fst.comp (Fast.snd.comp hh)

def balance (p : Signed) : Signed := (p.1 - p.2, p.2 - p.1)

def reduceDigit (p : Digit) : Digit := (balance p.1, balance p.2)

theorem balance_fast : Fast signed signed balance :=
  (Fast₂.binary_sub.comp Fast.fst Fast.snd).pair (Fast₂.binary_sub.comp Fast.snd Fast.fst)

theorem reduce_fast : Fast digitCode digitCode reduceDigit :=
  (balance_fast.comp Fast.fst).pair (balance_fast.comp Fast.snd)

theorem balance_value (p : Signed) : Signed.value (balance p) = Signed.value p := by
  simp only [balance, Signed.value]
  rcases le_total p.1 p.2 with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h]
    ring
  rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h, sub_zero]

theorem reduce_value (p : Digit) : Digit.value (reduceDigit p) = Digit.value p :=
  Complex.ext (balance_value _) (balance_value _)

theorem balance_bound (p : Signed) :
    ((balance p).1 : ℝ) ≤ |Signed.value p| ∧ ((balance p).2 : ℝ) ≤ |Signed.value p| := by
  have h (a b : ℕ) : ((a - b : ℕ) : ℝ) ≤ |(a : ℝ) - b| := by
    rcases le_total a b with ha | ha
    · rw [Nat.sub_eq_zero_of_le ha, Nat.cast_zero]
      exact abs_nonneg _
    rw [Nat.cast_sub ha]
    exact le_abs_self _
  exact ⟨h _ _, (h p.2 p.1).trans_eq (abs_sub_comm _ _)⟩

theorem reduced_within (p : Digit) (h : ‖Digit.value p‖ ≤ n) : Within (reduceDigit p) n := by
  have hx := (Complex.abs_re_le_norm _).trans h
  have hy := (Complex.abs_im_le_norm _).trans h
  exact ⟨Nat.cast_le.mp ((balance_bound p.1).1.trans hx),
    Nat.cast_le.mp ((balance_bound p.1).2.trans hx),
    Nat.cast_le.mp ((balance_bound p.2).1.trans hy),
    Nat.cast_le.mp ((balance_bound p.2).2.trans hy)⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
