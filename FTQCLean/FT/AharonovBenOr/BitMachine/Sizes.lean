/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Encoding

/-!
# Sizes of fixed arrays and variable-length records
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : ℕ}

theorem lists_bound {l : List α} {a : α → Bits} (h : ∀ i ∈ l, (a i).length ≤ n) :
    (lists a l).length ≤ l.length * (2 * n + 2) + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [lists_cons, List.length_cons, Nat.succ_mul l.length]
    have hh := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    omega

theorem array_bound {f : Fin n → α} (h : ∀ i, (a (f i)).length ≤ k) :
    (array n a f).length ≤ n * (2 * k + 2) + 1 := by
  unfold array
  apply (lists_bound (n := k) ?_).trans
  · rw [List.length_ofFn]
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact h i

theorem array_member (a : α → Bits) (f : Fin n → α) (i : Fin n) :
    (a (f i)).length ≤ (array n a f).length :=
  size_of_mem a (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem grid_member (X : Grid d) (i j : Fin d) :
    (digitCode (X i j)).length ≤ (grid d X).length :=
  (array_member digitCode (X i) j).trans (array_member _ X i)

theorem word_bound (w : Word (Fin m)) :
    (word m w).length ≤ w.length * (2 * m + 2) + 1 := by
  apply lists_bound
  intro i _
  rw [index, unary_length]
  exact i.isLt.le

theorem table_bound {l : Table (Fin m)} (h : ∀ w ∈ l, List.length w ≤ n) :
    (table m l).length ≤ l.length * (2 * (n * (2 * m + 2) + 1) + 2) + 1 := by
  apply lists_bound
  intro w hw
  exact (word_bound w).trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ (h w hw)))

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
