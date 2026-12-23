/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.WireSize
import FTQCLean.FT.AharonovBenOr.Printer.File.Replace

/-!
# Linear growth in a single gate substitution
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable (a : E → Bits) (b : F → Bits) (c : E → List (Token F)) (s : ℕ)

def limitSize [Fintype E] :=
  max (stretchFactor s + 1) (univ.sup fun g => (file b (c g)).length)

variable [Fintype E]

theorem limitSize_pos : 0 < limitSize b c s :=
  (Nat.succ_pos _).trans_le (le_max_left _ _)

theorem change_size (x : Token E) :
    (file b (change c s x)).length ≤ limitSize b c s * (2 * (tokenCode a x).length + 2) := by
  rcases x with g | ⟨i, p, q⟩
  · have h : (file b (c g)).length ≤ limitSize b c s :=
      le_trans (le_sup (f := fun g => (file b (c g)).length) (mem_univ g))
        (le_max_right _ _)
    exact h.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h : stretchFactor s + 1 ≤ limitSize b c s := le_max_left _ _
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  have hh := route_size s (i, p, q)
  have hp := stretchFactor_pos s
  change (lists (tokenCode b) [.inr (expandedRoute s (i, p, q))]).length ≤ _
  rw [lists_cons, lists_nil]
  simp only [tokenCode, FinitePrecision.BitTime.union, List.length_cons]
  nlinarith

theorem replace_size (l : List (Token E)) :
    (file b (replace c s l)).length ≤ limitSize b c s * (file a l).length := by
  induction l with
  | nil =>
    change 1 ≤ limitSize b c s * 1
    rw [mul_one]
    exact limitSize_pos _ _ _
  | cons x l ih =>
    change _ ≤ limitSize b c s * (lists (tokenCode a) (x :: l)).length
    rw [replace, List.flatMap_cons, ← replace, lists_cons, Nat.mul_add]
    exact (append_size _ _ _).trans (Nat.add_le_add (change_size a b c s x) ih)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
