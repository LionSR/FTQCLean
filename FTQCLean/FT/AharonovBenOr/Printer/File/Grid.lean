/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Stretch
import FTQCLean.FT.AharonovBenOr.Printer.File.Ordered

/-!
# Widening a register in a layer, including both panels

These equations use only the syntax of replacement by a circuit
and transport of the fault labels. The two applications are
rectangles and digit expansion.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

structure Widen {Q T : Ports} (G : Alphabet Q) (K : Alphabet T) (S : Ports)
    (Z : Type → Type) where
  net : {J : Type} → {A B : Ports} → Net G J A B → Net K (Z J) (grid A S) (grid B S)
  label : {I J : Type} → (I → J) → Z I → Z J
  index : ∀ {I J A B} (u : Net G I A B) (f : I → J), net (u.index f) = (net u).index (label f)
  serial : ∀ {J A B C} (u : Net G J A B) (v : Net G J B C),
    net (u.thenDo v) = (net u).thenDo (net v)
  parallel : ∀ {J} {A B C D : Ports} (u : Net G J A B) (v : Net G J C D),
    net (u.both v) = ((net u).both (net v)).wires (splitGrid A C S) (splitGrid B D S)
  wires : ∀ {J} {A B C D : Ports} (u : Net G J A B) (i : C ≃ A) (o : D ≃ B),
    net (u.wires i o) = (net u).wires (gridMove S i) (gridMove S o)

variable {Z : Type → Type}

theorem raise_left (S : Ports) (a : C → X × A) (b : D → X × A) :
    Sum.elim (raiseTile (C := C) (X := X) (A := A) S a)
      (raiseTile (C := D) (X := X) (A := A) S b) ∘ splitGrid C D S =
    raiseTile (C := side C D) (X := X) (A := A) S (Sum.elim a b) := by
  funext i
  rcases i with ⟨j | j, k⟩ <;> rfl

theorem Widen.tiles (W : Widen G K S Z) {u : Net G I A B} {v : Net G J C D}
    {s : Finset X} {a : C → X × A} {b : D → X × B} (h : Tiling u X s v a b) :
    Tiling (W.net u) X s (W.net v)
      (raiseTile (C := C) (X := X) (A := A) S a) (raiseTile (C := D) (X := X) (A := B) S b) := by
  induction h with
  | leaf i f => rw [W.index]; exact .leaf _ _
  | side _ _ e h k =>
    rw [W.parallel]
    have hr := (h.side k e).wires (splitGrid _ _ S) (splitGrid _ _ S)
    rw [← raise_left, ← raise_left]
    exact hr
  | wires _ i o h =>
    rw [W.wires]
    exact h.wires (gridMove S i) (gridMove S o)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
