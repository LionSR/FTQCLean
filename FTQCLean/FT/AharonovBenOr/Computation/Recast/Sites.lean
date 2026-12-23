/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Definition

/-!
# Substituting exactly one equivalent operation at each occupied site
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Recast

variable {E D : Ports} {W : Target.SetUp Q}

/-- Only the gates in the procedure count. A representative must have
the right input and output ports and the same channel on all matrices. -/
def Available (H : Alphabet Q) : {A B : Ports} → Net G J A B → Prop
  | _, _, .gate _ g => H.Has (G.gate g)
  | _, _, .thenDo u v => Available H u ∧ Available H v
  | _, _, .both u v => Available H u ∧ Available H v
  | _, _, .wires u _ _ => Available H u

theorem available_of_contains (h : H.Contains G) (u : Net G J A B) : Available H u := by
  induction u with
  | gate _ g => exact h g
  | thenDo _ _ a b | both _ _ a b => exact ⟨a, b⟩
  | wires _ _ _ a => exact a

inductive SameSites {Q : Ports} {G H : Alphabet Q} {J : Type} :
    {A B : Ports} → Net G J A B → Net H J A B → Prop
  | gate (j : J) (g : G.Symbol) (a : H.Symbol) (i : G.input g ≃ H.input a)
      (o : G.output g ≃ H.output a)
      (eq : ((H.gate a).reindex (move Q i) (move Q o)).map = (G.gate g).map) :
      SameSites (.gate j g) ((Net.gate j a).wires i o)
  | seq {A B C : Ports} {u : Net G J A B} {x : Net H J A B}
      {v : Net G J B C} {y : Net H J B C} (h : SameSites u x) (k : SameSites v y) :
      SameSites (u.thenDo v) (x.thenDo y)
  | par {A B C D : Ports} {u : Net G J A B} {x : Net H J A B}
      {v : Net G J C D} {y : Net H J C D} (h : SameSites u x) (k : SameSites v y) :
      SameSites (u.both v) (x.both y)
  | ports {A B C D : Ports} {u : Net G J A B} {x : Net H J A B}
      (h : SameSites u x) (i : C ≃ A) (o : D ≃ B) :
      SameSites (u.wires i o) (x.wires i o)

theorem Available.realize {u : Net G J A B} (h : Available H u) :
    ∃ v : Net H J A B, SameSites u v := by
  induction u with
  | gate j g =>
    obtain ⟨a, i, o, e⟩ := h
    exact ⟨_, .gate j g a i o e⟩
  | thenDo _ _ a b =>
    obtain ⟨_, ha⟩ := a h.1
    obtain ⟨_, hb⟩ := b h.2
    exact ⟨_, ha.seq hb⟩
  | both _ _ a b =>
    obtain ⟨_, ha⟩ := a h.1
    obtain ⟨_, hb⟩ := b h.2
    exact ⟨_, ha.par hb⟩
  | wires _ i o a =>
    obtain ⟨_, ha⟩ := a h
    exact ⟨_, ha.ports i o⟩

end Recast

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
