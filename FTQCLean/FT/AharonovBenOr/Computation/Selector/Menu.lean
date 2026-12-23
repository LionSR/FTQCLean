/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Junction

/-!
# A single bounded menu containing the bank, stored controls and selectors
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

def menu (G : Alphabet Q) (x : Q) : Alphabet Q where
  Symbol := G.Symbol ⊕ Option Op
  input
    | .inl g => G.input g
    | .inr (some g) => g.take
    | .inr none => side one Q
  output
    | .inl g => G.output g
    | .inr (some g) => g.give
    | .inr none => Q
  gate
    | .inl g => G.gate g
    | .inr (some g) => (alphabet x).gate g
    | .inr none => router x
  complete
    | .inl g => G.complete g
    | .inr (some g) => (alphabet x).complete g
    | .inr none => router_tp x

theorem menu_finite (G : Alphabet Q) [Finite G.Symbol] (x : Q) :
    Finite (menu G x).Symbol :=
  inferInstanceAs (Finite (G.Symbol ⊕ Option Op))

def arityBound (Q : Ports) (w : ℕ) := max w (max 5 (1 + Fintype.card Q))

theorem menu_bound (x : Q) (hg : G.Bounded w) : (menu G x).Bounded (arityBound Q w) := by
  rintro (g | (_ | g))
  · exact ⟨(hg g).1, (hg g).2.trans (le_max_left _ _)⟩
  · change 0 < arity (side one Q) Q ∧ arity (side one Q) Q ≤ _
    have hs : Fintype.card (side one Q) = 1 + Fintype.card Q := by
      change Fintype.card (Unit ⊕ Q) = _
      rw [Fintype.card_sum, Fintype.card_unit]
    unfold arity arityBound
    rw [hs]
    omega
  exact ⟨(Op.bounded g).1, (Op.bounded g).2.trans
    ((le_max_left _ _).trans (le_max_right _ _))⟩

def embed (x : Q) : {A B : Ports} → Net G J A B → Net (menu G x) J A B
  | _, _, .gate j g => Net.gate (G := menu G x) j (Sum.inl g)
  | _, _, .thenDo u v => .thenDo (embed x u) (embed x v)
  | _, _, .both u v => .both (embed x u) (embed x v)
  | _, _, .wires u i o => .wires (embed x u) i o

def storeOn (G : Alphabet Q) : {A B : Ports} → Circuit x J A B → Net (menu G x) J A B
  | _, _, .gate j g => Net.gate (G := menu G x) j (Sum.inr (some g))
  | _, _, .thenDo u v => .thenDo (storeOn G u) (storeOn G v)
  | _, _, .both u v => .both (storeOn G u) (storeOn G v)
  | _, _, .wires u i o => .wires (storeOn G u) i o

def picker (G : Alphabet Q) (x : Q) : Net (menu G x) Unit (side one Q) Q :=
  Net.gate (G := menu G x) () (Sum.inr none)

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
