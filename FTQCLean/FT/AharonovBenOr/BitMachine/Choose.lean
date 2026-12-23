/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Sum

/-!
# Conditional execution with a computed Boolean guard
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

def flag (b : Bool) : Bits := [b]

theorem Fast.cond {p : α → Bool} {f g : α → β} (hp : Fast a flag p)
    (hf : Fast a b f) (hg : Fast a b g) :
    Fast a b fun x => if p x then f x else g x := by
  let turn (z : Bool × α) : α ⊕ α := if z.1 then Sum.inl z.2 else Sum.inr z.2
  let c := fun x => false :: a x
  have h : Fast (both flag a) (union c c) turn :=
    (Fast.ignore_bit (union c c) (fun _ => true)).change_input
      (g := turn) (by rintro ⟨u, x⟩; cases u <;> rfl)
  have hu := Fast.ignore_bit a (fun _ => false)
  have ha := ((hf.comp hu).sum (hg.comp hu)).comp (h.comp (hp.pair (Fast.identity a)))
  apply ha.of_eq
  intro x
  cases p x <;> simp [turn]

theorem Fast.bool (f : Bool → β) (b : β → Bits) : Fast flag b f := by
  apply ((Fast.identity flag).cond (Fast.const (b := b) (f true))
    (Fast.const (f false))).of_eq
  intro z
  cases z <;> rfl

theorem Fast₂.bool (f : Bool → Bool → β) (b : β → Bits) : Fast₂ flag flag b f := by
  apply Fast₂.mk
  apply ((Fast.fst (a := flag) (b := flag)).cond
    ((Fast.bool (f true) b).comp Fast.snd)
    ((Fast.bool (f false) b).comp Fast.snd)).of_eq
  rintro ⟨x, y⟩
  cases x <;> rfl

theorem Fast.and {p q : α → Bool} (hp : Fast a flag p) (hq : Fast a flag q) :
    Fast a flag fun x => p x && q x :=
  (Fast₂.bool (· && ·) flag).comp hp hq

theorem Fast.not {p : α → Bool} (hp : Fast a flag p) :
    Fast a flag fun x => !(p x) :=
  (Fast.bool (!·) flag).comp hp

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
