/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Product

/-!
# Closure under ring operations and involution
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

variable {P : α → Prop} {f g : α → ℂ}

theorem Calculates.sub (h : Calculates a P f) (g' : Calculates a P g) :
    Calculates a P fun i => f i - g i := by
  have hn := PolyNumber.of_algebraic_small (z := -1) isAlgebraic_one.neg (by simp)
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add ((hn.const a P).mul g')

theorem Calculates.pow (h : Calculates a P f) (n : ℕ) :
    Calculates a P fun i => f i ^ n := by
  induction n with
  | zero => simpa using PolyNumber.one.const a P
  | succ n ih =>
    simp_rw [pow_succ]
    exact ih.mul h

theorem PolyNumber.add (h : PolyNumber x) (g : PolyNumber y) : PolyNumber (x + y) :=
  ((h.const unary (fun _ => True)).add (g.const _ _)).at_point 0 trivial

theorem PolyNumber.sub (h : PolyNumber x) (g : PolyNumber y) : PolyNumber (x - y) :=
  ((h.const unary (fun _ => True)).sub (g.const _ _)).at_point 0 trivial

theorem PolyNumber.mul (h : PolyNumber x) (g : PolyNumber y) : PolyNumber (x * y) :=
  ((h.const unary (fun _ => True)).mul (g.const _ _)).at_point 0 trivial

theorem PolyNumber.pow (h : PolyNumber x) (n : ℕ) : PolyNumber (x ^ n) :=
  ((h.const unary (fun _ => True)).pow n).at_point 0 trivial

theorem PolyNumber.two : PolyNumber 2 := by
  rw [← one_add_one_eq_two]
  exact one.add one

theorem PolyNumber.natCast (n : ℕ) : PolyNumber n := by
  induction n with
  | zero => simpa using zero
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ih.add one

def adjointDigit (v : Digit) : Digit := (v.1, v.2.swap)

theorem adjointDigit_value (v : Digit) :
    Digit.value (adjointDigit v) = star (Digit.value v) :=
  Complex.ext rfl (signed_swap _)

theorem PolyNumber.starred (h : PolyNumber z) : PolyNumber (star z) := by
  obtain ⟨v, hv, he⟩ := h
  have swap : Fast signed signed (@Prod.swap ℕ ℕ) := Fast.snd.pair Fast.fst
  refine ⟨fun i => adjointDigit (v i),
    (Fast.fst.comp hv).pair (swap.comp (Fast.snd.comp hv)), fun k => ?_⟩
  have hh : star ((2 : ℂ) ^ k * z) = (2 : ℂ) ^ k * star z := by simp
  rw [accurate_iff, adjointDigit_value, ← hh, ← star_sub, norm_star]
  exact accurate_iff.mp (he k)

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
