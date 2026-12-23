/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Format

/-!
# Reading a printed circuit back into a tree of ordered operations
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

inductive Tree (E : Type)
  | gate (e : E)
  | thenDo (u v : Tree E)
  | both (u v : Tree E) (i o : List ℕ)
  | wires (u : Tree E) (i o : List ℕ)

def ordered : {A B : Ports} → Net G J A B → Tree G.Symbol
  | _, _, .gate _ g => .gate g
  | _, _, .thenDo u v => .thenDo (ordered u) (ordered v)
  | _, _, .both (A := A) (B := B) (C := C) (D := D) u v =>
    .both (ordered u) (ordered v) (portSum A C) (portSum B D)
  | _, _, .wires u i o => .wires (ordered u) (portMap i) (portMap o)

def push : List (Tree E) → Token E → List (Tree E)
  | s, .inl e => .gate e :: s
  | v :: u :: s, .inr (0, _, _) => .thenDo u v :: s
  | v :: u :: s, .inr (1, i, o) => .both u v i o :: s
  | u :: s, .inr (2, i, o) => .wires u i o :: s
  | _, _ => []

theorem parse (u : Net G J A B) (s : List (Tree G.Symbol)) :
    (encode u).foldl push s = ordered u :: s := by
  induction u generalizing s with
  | gate => rfl
  | thenDo u v hu hv | both u v hu hv =>
    rw [encode, List.foldl_append, List.foldl_append, hu, hv]
    rfl
  | wires u i o hu =>
    rw [encode, List.foldl_append, hu]
    rfl

theorem unique {A' B' : Ports} {u : Net G J A B} {v : Net G I A' B'}
    {a : G.Symbol → Bits} (ha : Function.Injective a) (h : file a (encode u) = file a (encode v)) :
    ordered u = ordered v := by
  have he := congrArg (fun t => List.foldl push [] t) (file_inj ha h)
  simpa only [parse, List.cons.injEq, and_true] using he

theorem portMap_inj {e f : A ≃ B} (h : portMap e = portMap f) : e = f := by
  have he := List.ofFn_injective h
  apply Equiv.ext
  intro i
  have hi := congrFun he (Fintype.equivFin A i)
  simp only [Equiv.symm_apply_apply] at hi
  exact (Fintype.equivFin B).injective (Fin.ext hi)

theorem portSum_length (A C : Ports) :
    (portSum A C).length = Fintype.card A + Fintype.card C := by
  rw [portSum, order, List.length_ofFn]
  exact Fintype.card_sum

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
