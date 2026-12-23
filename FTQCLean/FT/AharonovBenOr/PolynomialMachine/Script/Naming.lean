/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Tagging
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.Carries

/-!
# Occurrence naming commutes with assembly of a rectangle

The two copies of a recovery circuit have disjoint event sets.
Paired banks are simultaneous. Erasure is used only to reason about
possible matrices, while the execution keeps all event names.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

variable {m : ℕ}

theorem Net.index_twice (u : Net G J A B) (f : J → H) (g : H → K) :
    (u.index f).index g = u.index (g ∘ f) := by
  induction u <;> simp_all only [Net.index, Function.comp_apply]

namespace Script

def name (u : Script G A B) (e : (tag u).keys → Fin m) :=
  (tag u).net.index e

theorem name_forget (u : Script G A B) (e : (tag u).keys → Fin m) :
    (name u e).forget = u :=
  (Net.forget_index _ _).trans (tag u).erases

theorem name_seq (u : Script G A B) (v : Script G B C)
    (e : (tag (u.thenDo v)).keys → Fin m) :
    name (u.thenDo v) e =
      (name u (fun i => e (Sum.inl i))).thenDo (name v (fun i => e (Sum.inr i))) := by
  exact congrArg₂ Net.thenDo
    (Net.index_twice (tag u).net (Sum.inl (β := (tag v).keys)) e)
    (Net.index_twice (tag v).net (Sum.inr (α := (tag u).keys)) e)

theorem name_pair (u : Script G A B) (v : Script G C D)
    (e : (tag (u.both v)).keys → Fin m) :
    name (u.both v) e =
      (name u (fun i => e (Sum.inl i))).both (name v (fun i => e (Sum.inr i))) := by
  exact congrArg₂ Net.both
    (Net.index_twice (tag u).net (Sum.inl (β := (tag v).keys)) e)
    (Net.index_twice (tag v).net (Sum.inr (α := (tag u).keys)) e)

theorem name_wire (u : Script G A B) (i : C ≃ A) (o : D ≃ B)
    (e : (tag (u.wires i o)).keys → Fin m) :
    name (u.wires i o) e = (name u e).wires i o := rfl

end Script

end

end FTQCLean.AharonovBenOr.LevelReduction
