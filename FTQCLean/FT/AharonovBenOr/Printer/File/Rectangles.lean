/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Widen
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Step

/-!
# Printing every rectangle of a book
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

variable (P : Book G S m)

theorem index_grow (u : Net G I A B) (f : I → J) :
    P.grow (u.index f) = (P.grow u).index (Prod.map f id) := by
  induction u with
  | gate j g =>
    rw [Net.index, Book.grow, Book.grow, indexed]
    rfl
  | thenDo u v hu hv =>
    rw [Net.index, Book.grow, Book.grow, Net.index, hu, hv]
  | both u v hu hv =>
    rw [Net.index, Book.grow, Book.grow, Net.index, Net.index, hu, hv]
  | wires u i o hu =>
    rw [Net.index, Book.grow, Book.grow, Net.index, hu]

def rectangles : Widen G G S (fun I => I × Fin m) where
  net := P.grow
  label f := Prod.map f id
  index := index_grow P
  serial _ _ := rfl
  parallel _ _ := rfl
  wires _ _ _ := rfl

def recipe (g : G.Symbol) :=
  specify (P.recipe g) ((natural_order (G.input g)).blocks S)
    ((natural_order (G.output g)).blocks S)

def growFile := replace (recipe P) (Fintype.card S)

theorem grow_file {u : Net G J A B} {x y l} (h : Spells u x y l) :
    Spells (P.grow u) (blocksOf S x) (blocksOf S y) (growFile P l) := by
  apply (rectangles P).spells (recipe P) _ h
  intro J j g
  exact (specified (P.recipe g) ((natural_order _).blocks S)
    ((natural_order _).blocks S)).index (Prod.mk j)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
