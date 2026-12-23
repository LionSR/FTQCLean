/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Copies
import FTQCLean.FT.AharonovBenOr.Printer.File.Dictionary
import FTQCLean.FT.AharonovBenOr.Printer.File.Implementation

/-!
# Printing an alphabet inclusion without changing port order
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

structure Inclusion (G H : Alphabet Q) where
  inj : G.Symbol → H.Symbol
  run : {J : Type} → {A B : Ports} → Net G J A B → Net H J A B
  leaf : ∀ {J : Type} (j : J) (g : G.Symbol),
    Spells (run (Net.gate j g)) (position _) (position _) [.inl (inj g)]
  index : ∀ {I J : Type} {A B : Ports} (u : Net G I A B) (a : I → J),
    run (u.index a) = (run u).index a
  seq : ∀ {J : Type} {A B C : Ports} (u : Net G J A B) (v : Net G J B C),
    run (u.thenDo v) = (run u).thenDo (run v)
  par : ∀ {J : Type} {A B C F : Ports} (u : Net G J A B) (v : Net G J C F),
    run (u.both v) = (run u).both (run v)
  wires : ∀ {J : Type} {A B C F : Ports} (u : Net G J A B) (i : C ≃ A) (o : F ≃ B),
    run (u.wires i o) = (run u).wires i o

namespace Inclusion

variable (P : Inclusion G H)

def translate := replace (fun g => [.inl (P.inj g)]) 1

theorem fast (e : G.Symbol ≃ Fin n) (b : H.Symbol → Bits) :
    Fast (file (symbol e)) (file b) P.translate :=
  replace_fast (fixed_gate e _ _) _

theorem tile {u : Net G I A B} {v : Net G J C F} {s : Finset X}
    {a : C → X × A} {b : F → X × B} (h : Tiling u X s v a b) :
    Tiling (P.run u) X s (P.run v) a b := by
  induction h with
  | leaf i t => rw [P.index]; exact .leaf _ _
  | side _ _ e h k => rw [P.par]; exact h.side k e
  | wires _ i o h => rw [P.wires]; exact h.wires i o

theorem script {u : Net G J A B} {a b l} (h : Spells u a b l) :
    Spells (P.run u) a b (P.translate l) := by
  unfold translate
  induction h with
  | gate j g => rw [replace_gate]; exact P.leaf j g
  | seq _ _ h k => rw [P.seq, replace_serial]; exact h.seq k
  | par _ _ h k => rw [P.par, replace_adjacent]; exact h.par k
  | wires _ i o h => rw [P.wires]; exact h.wires i o
  | numbers _ i o h =>
    rw [replace_route, stretch_one, stretch_one]
    exact h.numbers i o
  | tiles _ p z i o h =>
    rw [replace_tiles]
    exact h.tiles (P.tile p) z i o

end Inclusion

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
