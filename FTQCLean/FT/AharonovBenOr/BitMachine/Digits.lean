/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Binary

/-!
# Bounded right recursion over a binary integer
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

def number (l : Bits) := l.foldr Nat.bit 0

theorem number_bits (n : ℕ) : number n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    exact congrArg (Nat.bit b) ih

theorem number_size (t : Bits) : (number t).size ≤ t.length := by
  induction t with
  | nil => exact le_rfl
  | cons b l ih =>
    change (Nat.bit b (number l)).size ≤ l.length + 1
    by_cases h : Nat.bit b (number l) = 0
    · simp [h]
    rw [Nat.size_bit h]
    exact Nat.succ_le_succ ih

theorem Fast.digits {u : α → ℕ} {F : α → ℕ → β} {f : α → Bool × β → β} {r : α → ℕ}
    (hu : Fast a binary u) (hz : Fast a b fun x => F x 0)
    (hf : Fast₂ a (both flag b) b f)
    (he : ∀ x j v, f x (v, F x j) = F x (Nat.bit v j))
    (hr : Bound (length a) r)
    (hs : ∀ x (j : ℕ), j.size ≤ (u x).size → (b (F x j)).length ≤ r x) :
    Fast a b fun x => F x (u x) := by
  have hv (x : α) (t : Bits) : reduce f x (F x 0) t = F x (number t) := by
    induction t with
    | nil => rfl
    | cons v t ih =>
      change f x (v, reduce f x (F x 0) t) = F x (Nat.bit v (number t))
      rw [ih, he]
  have ht (x : α) (t : Bits) (h : (lists flag t).length ≤ (lists flag (u x).bits).length) :
      (b (reduce f x (F x 0) t)).length ≤ r x := by
    rw [hv]
    apply hs
    rw [bools_size, bools_size, Nat.size_eq_bits_len] at h
    exact (number_size _).trans (by omega)
  apply (Fast.foldr (Fast.bits.comp hu) hz hf hr ht).of_eq
  intro x
  rw [hv, number_bits]

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
