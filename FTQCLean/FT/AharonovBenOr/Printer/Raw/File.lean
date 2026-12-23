/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Vacant
import FTQCLean.FT.AharonovBenOr.Printer.Raw.Choice

/-!
# Physical syntax and hardware order for the measured computation on raw copies
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

open InputMap Entrance

variable (g : Adapter Q (words Y T)) {W : Alphabet T}
    (Z : Implementation (alphabet (g.gates G)) W n)

def laterFile (G : Alphabet Q) (l : List (Token G.Symbol)) :=
  ordinaryFile (g.gates G) (digitFile g G l)

def RawRead (u : Net G J A B) (p : Plan T (grid A Y)) (x : A → ℕ) (y : B → ℕ)
    (l : List (Token (alphabet (g.gates G)).Symbol)) :=
  ∃ q : Wiring W, q.Parses (expandFile Z l) ∧
    Describes (Z.expand ((g.expand u).primeInputs p)) (blocksOf Y x) (blocksOf Y y) q

variable {g Z} {u : Net G I A B} {v : Net G I B C} {p : Plan T (grid A Y)}
    {x : A → ℕ} {y : B → ℕ} {z : C → ℕ} {l : List (Token (alphabet (g.gates G)).Symbol)}
    {r' : List (Token G.Symbol)}

theorem RawRead.index (h : RawRead g Z u p x y l) (e : I → J) :
    RawRead g Z (u.index e) p x y l := by
  obtain ⟨q, hq, hu⟩ := h
  refine ⟨q, hq, ?_⟩
  have he : g.expand (u.index e) = (g.expand u).index e := (digits g G).index u e
  rw [he, index_prime, index_expand]
  exact hu.renamed _

theorem RawRead.seq (h : RawRead g Z u p x y l) (k : Spells v y z r') :
    RawRead g Z (u.thenDo v) p x z (l ++ laterFile g G r' ++ [serial]) := by
  obtain ⟨q, hq, hu⟩ := h
  obtain ⟨r, hr, hv⟩ := (expand_file Z (digit_file g k).ordinary).parses
  refine ⟨q.seq r, ?_, hu.seq hv⟩
  rw [expandFile, replace_serial]
  exact hq.seq hr

theorem replace_segments (c : E → List (Token F)) (l : ℕ → List (Token E)) (k n : ℕ) :
    replace c 1 (segments l k n) = segments (fun i => replace c 1 (l i)) k n := by
  induction n generalizing l with
  | zero => rw [segments, replace_tiles, segments]
  | succ n ih =>
    rw [segments, replace_adjacent, replace_tiles, ih]
    rfl

theorem expand_register [Nonempty X] {H : Alphabet T} (Z : Implementation H W n)
    (l : X → List (Token H.Symbol)) (a k : ℕ) :
    expandFile Z (registerFile l a k) = registerFile (fun i => expandFile Z (l i)) a k := by
  rw [registerFile, expandFile, replace_tiles, replace_segments]
  rfl

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
