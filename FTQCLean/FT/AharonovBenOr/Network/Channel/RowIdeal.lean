/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Reorder

/-!
# The noiseless circuit is unchanged by synchronization

The comparison on dual maps is exact, even on observations
outside the subalgebra of classical report events.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
theorem Net.ideal_seq (u : Net G J A B) (v : Net G J B C) :
    (u.thenDo v).ideal.adjoint.map = u.ideal.adjoint.map.comp v.ideal.adjoint.map :=
  LinearMap.ext (pull_comp _ _)

theorem Net.ideal_par (u : Net G J A B) (v : Net G J C D) :
    (u.both v).ideal.adjoint.map = pullPair u.ideal.adjoint.map v.ideal.adjoint.map :=
  (pullPair_pull _ _).symm

theorem Net.ideal_ports (u : Net G J A B) (i : C ≃ A) (o : D ≃ B) :
    (u.wires i o).ideal.adjoint.map = realign i o u.ideal.adjoint.map :=
  (realign_pull _ _ _).symm

theorem Reorders.ideal {u v : Net G J A B} (h : Reorders u v) :
    u.ideal.adjoint.map = v.ideal.adjoint.map := by
  induction h with
  | refl => rfl
  | trans _ _ a b => exact a.trans b
  | seq _ _ a b => rw [Net.ideal_seq, Net.ideal_seq, a, b]
  | par _ _ a b => rw [Net.ideal_par, Net.ideal_par, a, b]
  | ports _ _ _ a => rw [Net.ideal_ports, Net.ideal_ports, a]
  | assoc => simp only [Net.ideal_seq, LinearMap.comp_assoc]
  | swap => simp only [Net.ideal_seq, Net.ideal_par, pullPair_comp]
  | spread =>
    simp only [Net.ideal_seq, Net.ideal_ports]
    exact realign_comp _ _ _ _ _

end

end FTQCLean.AharonovBenOr.LevelReduction
