/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Stack

/-!
# Reading a fully expanded panel of identical gates or circuits
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

namespace Wiring

variable {l k : List (Token G.Symbol)} {p q : Wiring G}

theorem Parses.seq (h : Parses l p) (g : Parses k q) :
    Parses (l ++ k ++ [serial]) (p.seq q) := by
  intro s
  rw [List.foldl_append, List.foldl_append, h s, g _]
  rfl

theorem Parses.par (h : Parses l p) (g : Parses k q) :
    Parses (l ++ k ++ [adjacent]) (p.par q) := by
  intro s
  rw [List.foldl_append, List.foldl_append, h s, g _]
  rfl

theorem Parses.route (h : Parses l p) (i o : List ℕ) :
    Parses (l ++ [permute i o]) (p.route i o) := by
  intro s
  rw [List.foldl_append, h s]
  rfl

/-- There are `n + 1` copies including the leftmost one. -/
def copies (p : Wiring G) : ℕ → Wiring G
  | 0 => p
  | n + 1 => p.par (copies p n)

theorem Parses.layers (h : Parses l p) (n : ℕ) (s : List (Wiring G)) :
    (List.replicate n l).flatten.foldl next s = List.replicate n p ++ s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.foldl_append, h s, ih,
      List.replicate_succ', List.append_assoc]
    rfl

theorem parallel_stack (p : Wiring G) (n : ℕ) (s : List (Wiring G)) :
    (List.replicate n adjacent).foldl next (List.replicate (n + 1) p ++ s) =
      p.copies n :: s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ' (a := adjacent), List.foldl_append, List.replicate_succ',
      List.append_assoc, ih]
    rfl

theorem Parses.copies (h : Parses l p) (n : ℕ) :
    Parses (repeatFile (n + 1) l) (p.copies n) := by
  intro s
  rw [repeatFile, List.foldl_append, h.layers]
  exact parallel_stack p n s

theorem copy_counts (p : Wiring G) (n : ℕ) :
    (p.copies n).inputs = (n + 1) * p.inputs ∧
    (p.copies n).outputs = (n + 1) * p.outputs ∧
    (p.copies n).ticks = p.ticks ∧ (p.copies n).size = (n + 1) * p.size := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    simp only [copies, par, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2, max_self]
    have add (x : ℕ) : x + (n + 1) * x = (n + 1 + 1) * x := by
      rw [Nat.add_mul (n + 1) 1, one_mul, Nat.add_comm x]
    exact ⟨add _, add _, trivial, add _⟩

end Wiring

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
