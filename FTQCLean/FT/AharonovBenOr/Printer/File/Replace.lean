/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Stretch

/-!
# A uniform substitution on physical circuit files
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def change (c : E → List (Token F)) (s : ℕ) : Token E → List (Token F)
  | .inl g => c g
  | .inr (i, p, q) => [.inr (i, stretch s p, stretch s q)]

def replace (c : E → List (Token F)) (s : ℕ) (l : List (Token E)) :=
  l.flatMap (change c s)

variable (c : E → List (Token F)) (s : ℕ) (l r : List (Token E))

theorem replace_gate (g : E) : replace c s [.inl g] = c g := by
  simp [replace, change]

theorem replace_serial : replace c s (l ++ r ++ [serial]) =
    replace c s l ++ replace c s r ++ [serial] := by
  simp only [replace, List.flatMap_append]
  rfl

theorem replace_adjacent : replace c s (l ++ r ++ [adjacent]) =
    replace c s l ++ replace c s r ++ [adjacent] := by
  simp only [replace, List.flatMap_append]
  rfl

theorem replace_route (p q : List ℕ) : replace c s (l ++ [permute p q]) =
    replace c s l ++ [permute (stretch s p) (stretch s q)] := by
  rw [replace, List.flatMap_append]
  rfl

theorem replace_tiles (n : ℕ) :
    replace c s (repeatFile n l) = repeatFile n (replace c s l) := by
  have h (k : ℕ) : replace c s (List.replicate k l).flatten =
      (List.replicate k (replace c s l)).flatten := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, replace, List.flatMap_append,
        ← replace, ← replace, ih, List.replicate_succ, List.flatten_cons]
  have g (k : ℕ) : replace c s (List.replicate k adjacent) = List.replicate k adjacent := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, replace, List.flatMap_cons, ← replace, ih,
        List.replicate_succ]
      rfl
  rw [repeatFile, replace, List.flatMap_append, ← replace, ← replace, h, g]
  rfl

theorem stretch_one (p : List ℕ) : stretch 1 p = p := by
  induction p with
  | nil => rfl
  | cons i p h =>
    rw [stretch, List.flatMap_cons, ← stretch, h]
    simp [digitRow]

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
