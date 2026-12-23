/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.LinkTensor

/-!
# Structural removal of unused wires

A comparison circuit may carry extra wires until its final readout.
It must implement the same visible vertices. Only a vertex with
no outgoing wires can be replaced without inspecting its gate.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

inductive Extension {Q : Ports} {G : Alphabet Q} {J : Type} :
    {A B C D : Ports} → (A → C) → (B → D) → Net G J A B → Net G J C D → Prop
  | same {A B : Ports} (u : Net G J A B) : Extension id id u u
  | sink {A B C D : Ports} {i : A → C} {o : B → D}
      {u : Net G J A B} {v : Net G J C D} (h : IsEmpty B) : Extension i o u v
  | thenDo {A B C D E F : Ports} {i : A → C} {o : B → D} {g : E → F}
      {u : Net G J A B} {v : Net G J C D} {w : Net G J B E} {z : Net G J D F}
      (h : Extension i o u v) (k : Extension o g w z) :
      Extension i g (.thenDo u w) (.thenDo v z)
  | both {A B C D E F H K : Ports} {i : A → C} {o : B → D} {f : E → H} {g : F → K}
      {u : Net G J A B} {v : Net G J C D} {w : Net G J E F} {z : Net G J H K}
      (h : Extension i o u v) (k : Extension f g w z) :
      Extension (onBoth i f) (onBoth o g) (.both u w) (.both v z)
  | attach {A B C D E F : Ports} {i : A → C} {o : B → D}
      {u : Net G J A B} {v : Net G J C D} (h : Extension i o u v) (w : Net G J E F) :
      Extension (onLeft E i) (onLeft F o) u (.both v w)
  | wires {A B C D E F H K : Ports} {i : A → C} {o : B → D}
      {i' : E → H} {o' : F → K} {u : Net G J A B} {v : Net G J C D}
      (h : Extension i o u v) (a : E ≃ A) (b : F ≃ B) (c : H ≃ C) (d : K ≃ D)
      (ha : ∀ x, c (i' x) = i (a x)) (hb : ∀ y, d (o' y) = o (b y)) :
      Extension i' o' (.wires u a b) (.wires v c d)
  | reroute {A B C D E F : Ports} {i : A → C} {o : B → D}
      {i' : A → E} {o' : B → F} {u : Net G J A B} {v : Net G J C D}
      (h : Extension i o u v) (a : E ≃ C) (b : F ≃ D)
      (ha : ∀ x, a (i' x) = i x) (hb : ∀ y, b (o' y) = o y) :
      Extension i' o' u (.wires v a b)

variable {i : A → C} {o : B → D} {u : Net G J A B} {v : Net G J C D}

theorem Extension.run (h : Extension i o u v) (a : J → Bool) (d : Hardware G J) :
    Link i o (u.run a d) (v.run a d) := by
  induction h with
  | same => exact Link.refl _
  | sink h => exact Link.sink h (Net.run_tp _ _ _) (Net.run_tp _ _ _)
  | thenDo _ _ e f => exact e.thenDo f
  | both _ _ e f => exact e.both f
  | attach _ w e => exact e.attach _ (w.run_tp a d)
  | wires _ j k l m x y e => exact e.wires j k l m x y
  | reroute _ j k x y e => exact e.reroute j k x y

end

end FTQCLean.AharonovBenOr.LevelReduction
