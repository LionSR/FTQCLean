/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Numbers
import FTQCLean.FT.AharonovBenOr.Network.Read.Parallel

/-!
# A disjoint family of copies of an actual network

The arbitrary order chosen when assembling the physical loading
and readout panels has no influence on the file. Each leaf has
a distinct external row and the same circuit on that row.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

inductive Tiling (u : Net G I A B) (X : Ports) {J : Type} :
    {C D : Ports} → Finset X → Net G J C D → (C → X × A) → (D → X × B) → Prop
  | leaf (i : X) (tag : I → J) :
      Tiling u X {i} (u.index tag) (Prod.mk i) (Prod.mk i)
  | side {C D U V : Ports} {s t : Finset X}
      {v : Net G J C D} {w : Net G J U V}
      {a : C → X × A} {b : D → X × B} {c : U → X × A} {d : V → X × B}
      (h : Tiling u X s v a b) (k : Tiling u X t w c d) (e : Disjoint s t) :
      Tiling u X (s ∪ t) (v.both w) (Sum.elim a c) (Sum.elim b d)
  | wires {C D U V : Ports} {s : Finset X} {v : Net G J C D}
      {a : C → X × A} {b : D → X × B} (h : Tiling u X s v a b)
      (i : U ≃ C) (o : V ≃ D) :
      Tiling u X s (v.wires i o) (a ∘ i) (b ∘ o)

theorem indexed (u : Net G I A B) (a : I → J) (b : J → L) :
    (u.index a).index b = u.index (b ∘ a) := by
  induction u <;> simp_all only [Net.index, Function.comp_apply]

theorem Tiling.index {u : Net G I A B} {v : Net G J C D} {s : Finset X}
    {a : C → X × A} {b : D → X × B} (h : Tiling u X s v a b) (f : J → L) :
    Tiling u X s (v.index f) a b := by
  induction h with
  | leaf i t => rw [indexed]; exact .leaf _ _
  | side _ _ e hv hw => exact hv.side hw e
  | wires _ i o h => exact h.wires i o

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
