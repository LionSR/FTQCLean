/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.ExtendBorn

/-!
# Comparisons with matching physical discard locations

For an error coherently shared between vertices one cannot drop
a whole hidden subcircuit using trace preservation of each factor.
The relation below pairs an actual trace with a single companion
vertex. Every other visible vertex keeps its label.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
structure Companion (G : Alphabet Q) where
  paired : ∀ g f, (G.input g → G.input f) → (G.output g → G.output f) → Prop
  empty : ∀ {g f i o}, paired g f i o → IsEmpty (G.output g)

inductive Shadow {Q : Ports} {G : Alphabet Q} (R : Companion G) {J : Type} :
    {A B C D : Ports} → (A → C) → (B → D) → Net G J A B → Net G J C D → Prop
  | same {A B : Ports} (u : Net G J A B) : Shadow R id id u u
  | sink (j : J) {g f : G.Symbol} {i : G.input g → G.input f} {o : G.output g → G.output f}
      (h : R.paired g f i o) : Shadow R i o (.gate j g) (.gate j f)
  | thenDo {A B C D E F : Ports} {i : A → C} {o : B → D} {g : E → F}
      {u : Net G J A B} {v : Net G J C D} {w : Net G J B E} {z : Net G J D F}
      (h : Shadow R i o u v) (k : Shadow R o g w z) :
      Shadow R i g (.thenDo u w) (.thenDo v z)
  | both {A B C D E F H K : Ports} {i : A → C} {o : B → D} {f : E → H} {g : F → K}
      {u : Net G J A B} {v : Net G J C D} {w : Net G J E F} {z : Net G J H K}
      (h : Shadow R i o u v) (k : Shadow R f g w z) :
      Shadow R (onBoth i f) (onBoth o g) (.both u w) (.both v z)
  | attach {A B C D E F : Ports} {i : A → C} {o : B → D}
      {u : Net G J A B} {v : Net G J C D} (h : Shadow R i o u v) (w : Net G J E F) :
      Shadow R (onLeft E i) (onLeft F o) u (.both v w)
  | wires {A B C D E F H K : Ports} {i : A → C} {o : B → D}
      {i' : E → H} {o' : F → K} {u : Net G J A B} {v : Net G J C D}
      (h : Shadow R i o u v) (a : E ≃ A) (b : F ≃ B) (c : H ≃ C) (d : K ≃ D)
      (ha : ∀ x, c (i' x) = i (a x)) (hb : ∀ y, d (o' y) = o (b y)) :
      Shadow R i' o' (.wires u a b) (.wires v c d)
  | reroute {A B C D E F : Ports} {i : A → C} {o : B → D}
      {i' : A → E} {o' : B → F} {u : Net G J A B} {v : Net G J C D}
      (h : Shadow R i o u v) (a : E ≃ C) (b : F ≃ D)
      (ha : ∀ x, a (i' x) = i x) (hb : ∀ y, b (o' y) = o y) :
      Shadow R i' o' u (.wires v a b)

variable {R : Companion G} {i : A → C} {o : B → D} {u : Net G J A B} {v : Net G J C D}

theorem Shadow.extension (h : Shadow R i o u v) : Extension i o u v := by
  induction h with
  | same => exact Extension.same _
  | sink _ h => exact Extension.sink (R.empty h)
  | thenDo _ _ e f => exact e.thenDo f
  | both _ _ e f => exact e.both f
  | attach _ w e => exact e.attach w
  | wires _ j k l n x y e => exact e.wires j k l n x y
  | reroute _ j k x y e => exact e.reroute j k x y

theorem Shadow.index (h : Shadow R i o u v) (a : J → O) :
    Shadow R i o (u.index a) (v.index a) := by
  induction h with
  | same => exact Shadow.same _
  | sink j h => exact Shadow.sink (a j) h
  | thenDo _ _ e f => exact e.thenDo f
  | both _ _ e f => exact e.both f
  | attach _ w e => exact e.attach (w.index a)
  | wires _ j k l n x y e => exact e.wires j k l n x y
  | reroute _ j k x y e => exact e.reroute j k x y

end

end FTQCLean.AharonovBenOr.LevelReduction
