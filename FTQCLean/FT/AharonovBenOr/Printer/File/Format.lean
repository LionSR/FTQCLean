/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Tiles
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Parser

/-!
# A port-ordered physical circuit file

Use the same bit and token codes as the algebraic compiler. Normalize
parallel tokens into concatenation and a separate permutation. Copies
are written in full, one gate token per physical occurrence.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def adjacent : Token E := .inr (1, [], [])

def permute (p q : List ℕ) : Token E := .inr (2, p, q)

def repeatFile (n : ℕ) (l : List (Token E)) :=
  (List.replicate n l).flatten ++ List.replicate (n - 1) adjacent

def routeList (x : A → ℕ) (h : Numbering (A := A) x) (y : A → ℕ) :=
  List.ofFn (fun i => y (h.rank.symm i))

structure RouteFor {A : Ports} (outer inner : A → ℕ) (p : List ℕ) : Prop where
  order : Numbering (A := A) outer
  size : p.length = Fintype.card A
  atPort : ∀ i, p[outer i]? = some (inner i)

theorem route_spec {x : A → ℕ} (h : Numbering (A := A) x) (y : A → ℕ) :
    RouteFor (A := A) x y (routeList x h y) := by
  refine ⟨h, List.length_ofFn, fun i => ?_⟩
  have hi := h.lt i
  rw [routeList, List.getElem?_eq_getElem (by simpa using hi), List.getElem_ofFn]
  change some (y (h.rank.symm (h.rank i))) = _
  rw [Equiv.symm_apply_apply]

inductive Spells {Q : Ports} {G : Alphabet Q} :
    {J : Type} → {A B : Ports} → Net G J A B → (A → ℕ) → (B → ℕ) →
      List (Token G.Symbol) → Prop
  | gate {J : Type} (j : J) (g : G.Symbol) :
      Spells (Net.gate (G := G) j g) (position _) (position _) [.inl g]
  | seq {J : Type} {A B C : Ports} {u : Net G J A B} {v : Net G J B C}
      {x y z l r} (h : Spells u x y l) (k : Spells v y z r) :
      Spells (u.thenDo v) x z (l ++ r ++ [serial])
  | par {J : Type} {A B C D : Ports} {u : Net G J A B} {v : Net G J C D}
      {x y z w l r} (h : Spells u x y l) (k : Spells v z w r) :
      Spells (u.both v) (concatenate x z) (concatenate y w) (l ++ r ++ [adjacent])
  | wires {J : Type} {A B C D : Ports} {u : Net G J A B} {x y l}
      (h : Spells u x y l) (i : C ≃ A) (o : D ≃ B) :
      Spells (u.wires i o) (x ∘ i) (y ∘ o) l
  | numbers {J : Type} {A B : Ports} {u : Net G J A B} {x y a b p q l}
      (h : Spells u x y l) (i : RouteFor (A := A) a x p) (o : RouteFor (A := B) b y q) :
      Spells u a b (l ++ [permute p q])
  | tiles {I J : Type} {X A B C D : Ports} [Nonempty X] {u : Net G I A B}
      {v : Net G J C D} {x y l} {z : X → ℕ} {a : C → X × A} {b : D → X × B}
      (h : Spells u x y l) (p : Tiling u X univ v a b)
      (hz : Numbering (A := X) z)
      (i : Numbering (A := C) (productOrder (A := X) (B := A) z x ∘ a))
      (o : Numbering (A := D) (productOrder (A := X) (B := B) z y ∘ b)) :
      Spells v (productOrder (A := X) (B := A) z x ∘ a)
        (productOrder (A := X) (B := B) z y ∘ b) (repeatFile (Fintype.card X) l)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
