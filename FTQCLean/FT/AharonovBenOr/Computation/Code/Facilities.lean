/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Range
import FTQCLean.FT.AharonovBenOr.Computation.Code.Gates

/-!
# Why a computation code supplies the laboratory operations

Definition 20 requires a same-alphabet correction on every density
matrix. In the primitive model of page 1223 this forces both adding
a blank and discarding. Waits are occupied locations as in Definition 5.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace ComputationCode

open Target

private theorem smaller {g : G.Symbol} {M : Device Q A B}
    (h : G.Represents g M) (ht : Fintype.card A < Fintype.card B) :
    Fintype.card (G.input g) < Fintype.card (G.output g) := by
  obtain ⟨i, o, _⟩ := h
  rw [← Fintype.card_congr i, ← Fintype.card_congr o]
  exact ht

private theorem larger {g : G.Symbol} {M : Device Q A B}
    (h : G.Represents g M) (ht : Fintype.card B < Fintype.card A) :
    Fintype.card (G.output g) < Fintype.card (G.input g) := by
  obtain ⟨i, o, _⟩ := h
  rw [← Fintype.card_congr i, ← Fintype.card_congr o]
  exact ht

variable {W : SetUp Q}

theorem RangeWitness.blank [Nontrivial Q] (c : RangeWitness G) (h : Basic W G) :
    G.Has (Instruction.operation (T := W) .fresh) := by
  by_contra hn
  apply c.nonunital
  refine (Net.balance (up := false) ?_ c.correction).2 rfl
  intro g
  rcases h g with ⟨he, hu⟩ | hf | hd
  · exact ⟨he.ge, fun _ => hu⟩
  · exact (hn ⟨g, hf⟩).elim
  have hlt := larger hd (show Fintype.card start < Fintype.card one by decide)
  exact ⟨hlt.le, fun he => (hlt.ne he.symm).elim⟩

theorem RangeWitness.discard [Nontrivial Q] (c : RangeWitness G) (h : Basic W G) :
    G.Has (Instruction.operation (T := W) .discard) := by
  by_contra hn
  apply c.nonunital
  refine (Net.balance (up := true) ?_ c.correction).2 rfl
  intro g
  rcases h g with ⟨he, hu⟩ | hf | hd
  · exact ⟨he.le, fun _ => hu⟩
  · have hlt := smaller hf (show Fintype.card start < Fintype.card one by decide)
    exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩
  exact (hn ⟨g, hd⟩).elim

/-- The universal letters are actual gates of the given family.
This premise says nothing about adding, resetting or removing space. -/
def Letters (G : Alphabet Q) (W : SetUp Q) :=
  ∀ u : W.letters, G.Has (Instruction.operation (T := W) (.apply u))

theorem RangeWitness.available (c : RangeWitness G.clocked)
    (h : Basic W G) (hw : W.Valid) (hu : Letters G W) : G.clocked.UniversalFamily := by
  let : Nontrivial Q := hw.alphabet_size
  refine ⟨W, hw, ?_⟩
  intro g
  rcases g with u | _ | _ | _
  · exact (hu u).clocked
  · exact G.clocked_idle
  · exact c.blank (Basic.clocked W h)
  exact c.discard (Basic.clocked W h)

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
