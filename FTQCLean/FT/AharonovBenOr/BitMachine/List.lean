/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Cases

/-!
# Linear-size lists of variable length descriptions
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

def lists (a : α → Bits) : List α → Bits
  | [] => [false]
  | x :: l => true :: pair (a x) (lists a l)

@[simp] theorem lists_nil (a : α → Bits) : (lists a []).length = 1 := rfl

@[simp] theorem lists_cons (a : α → Bits) (x : α) (l : List α) :
    (lists a (x :: l)).length = 2 * (a x).length + 2 + (lists a l).length := by
  rw [lists, List.length_cons, pair_length]
  omega

theorem count_le (a : α → Bits) (l : List α) : l.length ≤ (lists a l).length := by
  induction l <;> simp_all only [List.length_nil, lists_nil, List.length_cons, lists_cons] <;>
    omega

theorem split_size (a : α → Bits) (l t : List α) :
    (lists a (l ++ t)).length + 1 = (lists a l).length + (lists a t).length := by
  induction l with
  | nil => simp [Nat.add_comm]
  | cons x l ih =>
    rw [List.cons_append, lists_cons, lists_cons]
    omega

theorem size_of_mem {x : α} {l : List α} (a : α → Bits) (h : x ∈ l) :
    (a x).length ≤ (lists a l).length := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [lists_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact (ih h).trans (Nat.le_add_left _ _)

def unpack : List α → (α × List α) ⊕ Unit
  | [] => .inr ()
  | x :: l => .inl (x, l)

theorem Fast.unpack (a : α → Bits) :
    Fast (lists a) (union (both a (lists a)) empty) BitTime.unpack := by
  apply (Fast.identity (lists a)).change_output
  intro l
  cases l <;> rfl

theorem Fast.list_cases {f : α × List α → β} (hf : Fast (both a (lists a)) b f)
    (v : β) :
    Fast (lists a) b (fun l => l.casesOn v (fun x t => f (x, t))) := by
  apply ((hf.sum (Fast.const v)).comp (Fast.unpack a)).of_eq
  intro l
  cases l <;> rfl

theorem Fast₂.cons : Fast₂ a (lists a) (lists a) (@List.cons α) := by
  apply Fast₂.mk
  exact ((Fast.identity _).prefix [true]).change_output fun _ => rfl

theorem Fast.tail (a : α → Bits) : Fast (lists a) (lists a) List.tail := by
  apply (Fast.snd.list_cases []).of_eq
  intro l
  cases l <;> rfl

theorem Fast.head (a : α → Bits) : Fast (lists a) (optional a) List.head? := by
  apply (((Fast.some a).comp Fast.fst).list_cases none).of_eq
  intro l
  cases l <;> rfl

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
