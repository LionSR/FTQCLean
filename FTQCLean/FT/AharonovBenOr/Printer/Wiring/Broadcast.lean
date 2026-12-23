/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Symbols
import FTQCLean.FT.AharonovBenOr.Printer.File.Recursion

/-!
# The repeated classical input in the exact order used by the hardware
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def broadcast (s : ℕ) (l : List E) := l.flatMap fun x => List.replicate s x

theorem broadcast_length (s : ℕ) (l : List E) : (broadcast s l).length = l.length * s := by
  induction l with
  | nil => simp [broadcast]
  | cons x l ih =>
    rw [broadcast, List.flatMap_cons, List.length_append, List.length_replicate, ← broadcast,
      ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem broadcast_at {l : List E} {i j s : ℕ} {a : E} (h : l[i]? = some a)
    (hj : j < s) : (broadcast s l)[i * s + j]? = some a := by
  induction l generalizing i with
  | nil => simp at h
  | cons x l ih =>
    rw [broadcast, List.flatMap_cons]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      rw [Nat.zero_mul, Nat.zero_add,
        List.getElem?_append_left (by rwa [List.length_replicate]),
        List.getElem?_eq_getElem (by rwa [List.length_replicate]),
        List.getElem_replicate, h]
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      rw [Nat.succ_mul, List.getElem?_append_right (by rw [List.length_replicate]; omega),
        List.length_replicate, show i * s + s + j - s = i * s + j by omega]
      exact ih h

variable {x : A → ℕ}

theorem broadcast_word (S : Ports) (hx : Numbering (A := A) x) (a : A → E) :
    broadcast (Fintype.card S) (symbols hx a) =
      symbols (hx.blocks S) (fun i => a i.1) := by
  apply symbols_eq (hx.blocks S)
  · rw [broadcast_length, symbols_length, grid_card]
  intro i
  exact broadcast_at (symbols_at hx a i.1) ((natural_order S).lt i.2)

theorem repeated_word (S : Ports) (r : ℕ) (hx : Numbering (A := A) x) (a : Wire A Q) :
    (broadcast (Fintype.card S))^[r] (symbols hx a) =
      symbols (hx.region S r) (Entrance.repetition S r a) := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, broadcast_word, Entrance.repetition]
    exact ih _ _

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
