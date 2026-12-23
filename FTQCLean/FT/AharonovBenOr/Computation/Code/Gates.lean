/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.UniversalFamily

/-!
# Gate families and absent operations in Sections 2 and 7

Waiting is a physical location on one wire. Each non-wait symbol
is a supplied gate. The classification permits every unitary and
more generally any square unital channel in addition to the two
changes of width specified on page 1223.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

namespace Alphabet

def idle (Q : Ports) : Device Q one one := KrausFamily.single (1 : Act Q one one)

def clocked (G : Alphabet Q) : Alphabet Q where
  Symbol := Option G.Symbol
  input := fun g => Option.elim g one G.input
  output := fun g => Option.elim g one G.output
  gate
    | none => idle Q
    | some g => G.gate g
  complete
    | none => Coding.identity_tp _ _
    | some g => G.complete g

def Represents (G : Alphabet Q) (g : G.Symbol) (M : Device Q A B) :=
  ∃ (i : A ≃ G.input g) (o : B ≃ G.output g),
    ((G.gate g).reindex (move Q i) (move Q o)).map = M.map

theorem Represents.own (G : Alphabet Q) (g : G.Symbol) : G.Represents g (G.gate g) := by
  refine ⟨Equiv.refl _, Equiv.refl _, ?_⟩
  rw [← forward_route]
  rfl

theorem Has.clocked {M : Device Q A B} (h : G.Has M) : G.clocked.Has M := by
  obtain ⟨g, he⟩ := h
  exact ⟨some g, he⟩

theorem clocked_idle (G : Alphabet Q) : G.clocked.Has (idle Q) :=
  ⟨none, Represents.own G.clocked none⟩

theorem clocked_bound (hg : G.Bounded b) : G.clocked.Bounded (max 1 b) := by
  intro g
  rcases g with _ | g
  · change 0 < arity one one ∧ arity one one ≤ _
    rw [show arity one one = 1 by decide]
    exact ⟨Nat.one_pos, le_max_left _ _⟩
  exact ⟨(hg g).1, (hg g).2.trans (le_max_right _ _)⟩

end Alphabet

namespace ComputationCode

open Target

variable (W : SetUp Q)

/-- The two nonsquare gate types have their actual channel semantics. -/
def Basic (G : Alphabet Q) :=
  ∀ g : G.Symbol,
    (Fintype.card (G.input g) = Fintype.card (G.output g) ∧ (G.gate g).map 1 = 1) ∨
      G.Represents g (Instruction.operation (T := W) .fresh) ∨
      G.Represents g (Instruction.operation (T := W) .discard)

theorem Basic.clocked (h : Basic W G) : Basic W G.clocked := by
  intro g
  rcases g with _ | g
  · left
    change Fintype.card one = Fintype.card one ∧ (Alphabet.idle Q).map 1 = 1
    exact ⟨rfl, by simp [Alphabet.idle, KrausFamily.map_single]⟩
  exact h g

theorem target_basic : Basic W (alphabet W) := by
  intro g
  rcases g with u | _ | _ | _
  · left
    change Fintype.card W.arity = Fintype.card W.arity ∧
      (KrausFamily.single u.val.val).map 1 = 1
    rw [KrausFamily.map_single, Matrix.mul_one]
    exact ⟨rfl, u.val.property.2⟩
  · left
    change Fintype.card one = Fintype.card one ∧ (Alphabet.idle Q).map 1 = 1
    exact ⟨rfl, by simp [Alphabet.idle, KrausFamily.map_single]⟩
  · exact Or.inr (Or.inl (Alphabet.Represents.own _ _))
  exact Or.inr (Or.inr (Alphabet.Represents.own _ _))

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
