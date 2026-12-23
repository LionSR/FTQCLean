/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Names

/-!
# Binary subtraction with a possible incoming borrow
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

open Fast (fst snd)

abbrev Borrow := (Bool × Bool) × Pair

def borrowCode := both (both flag flag) numerals

def borrow (p : Pair) : Borrow :=
  (order p, p.1 - p.2, p.1 - p.2 - 1)

/-- Store the positive part and its predecessor. The high-column
comparison resolves the two cases where a subtraction saturates. -/
def columnSub (b : Bool × Bool) (r : Borrow) : Borrow :=
  let even := 2 * r.2.1
  let before := if r.1.1 then 0 else Nat.bit true r.2.2
  let after := if r.1.2 then Nat.bit true r.2.1 else 0
  (columnOrder b r.1,
    if b.1 then if b.2 then (even, before) else (after, even)
    else if b.2 then (before, 2 * r.2.2) else (even, before))

theorem columnSub_spec (p : Pair) :
    columnSub (low p) (borrow (high p 1)) = borrow p := by
  apply Prod.ext
  · exact columnOrder_spec p
  have ha := Nat.mod_two_of_bodd p.1
  have hb := Nat.mod_two_of_bodd p.2
  cases h : p.1.bodd <;> cases k : p.2.bodd <;>
    simp [columnSub, borrow, low, order, high, h, k] at ha hb ⊢ <;>
    split_ifs <;> omega

theorem columnSub_fast : Fast₂ (both flag flag) borrowCode borrowCode columnSub := by
  let a := both (both flag flag) borrowCode
  have f : Fast a binary fun p => p.2.2.1 := fst.comp (snd.comp snd)
  have g : Fast a binary fun p => p.2.2.2 := snd.comp (snd.comp snd)
  have pre := (fst.comp (fst.comp snd) : Fast a flag _).cond (Fast.const 0)
    (Fast₂.bit.comp (Fast.const true) g)
  have post := (snd.comp (fst.comp snd) : Fast a flag _).cond
    (Fast₂.bit.comp (Fast.const true) f) (Fast.const 0)
  have even := Fast.double.comp f
  apply Fast₂.mk
  exact (columnOrder_fast.comp fst (fst.comp snd)).pair
    ((fst.comp fst).cond ((snd.comp fst).cond (even.pair pre) (post.pair even))
      ((snd.comp fst).cond (pre.pair (Fast.double.comp g)) (even.pair pre)))

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
