/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerBitRecursion

/-!
# Case analysis with and without an extra argument
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

def empty (_ : Unit) : Bits := []

def optional (a : α → Bits) : Option α → Bits
  | some x => true :: a x
  | none => [false]

theorem Fast₂.cases {f : α → γ → δ} {g : β → γ → δ}
    (hf : Fast₂ a c d f) (hg : Fast₂ b c d g) :
    Fast₂ (union a b) c d (fun x y => Sum.elim (fun i => f i y) (fun j => g j y) x) := by
  let flip : (α ⊕ β) × γ → (α × γ) ⊕ (β × γ)
    | (.inl x, z) => .inl (x, z)
    | (.inr x, z) => .inr (x, z)
  have ha : Fast (both (union a b) c) (union (both a c) (both b c)) flip :=
    (Fast.ignore_bit _ (fun _ => true)).change_input (g := flip)
      (by rintro ⟨x, y⟩; cases x <;> rfl)
  apply Fast₂.mk
  apply ((Fast.sum hf hg).comp ha).of_eq
  rintro ⟨x, y⟩
  cases x <;> rfl

theorem Fast.optional_cases {f : α → β} (hf : Fast a b f) (y : β) :
    Fast (optional a) b (fun o => o.elim y f) := by
  let u : Option α → α ⊕ Unit := fun x => x.elim (.inr ()) .inl
  have hc (x) : optional a x = union a empty (u x) := by cases x <;> rfl
  apply ((Fast.sum hf (Fast.const (a := empty) y)).change_input hc).of_eq
  intro x
  cases x <;> rfl

theorem Fast₂.getD : Fast₂ (optional a) a a (@Option.getD α) := by
  let u : Option α × α → (α ⊕ Unit) × α :=
    fun p => (p.1.elim (.inr ()) .inl, p.2)
  have hl : Fast₂ a a a (fun x _ => x) := Fast.fst
  have hr : Fast₂ empty a a (fun _ y => y) := Fast.snd
  apply Fast₂.mk
  have hc : Fast (both (optional a) a) (both (union a empty) a) u :=
    (Fast.identity _).change_input (g := u) (by rintro ⟨x, y⟩; cases x <;> rfl)
  apply (Fast.comp (hl.cases hr) hc).of_eq
  rintro ⟨x, y⟩
  cases x <;> rfl

theorem Fast.some (a : α → Bits) : Fast a (optional a) Option.some :=
  ((Fast.identity _).prefix [true]).change_output fun _ => rfl

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
