/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Facilities
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.SourceWidth

/-!
# Positive and negative tests for the range hypothesis

Appending a fixed second symbol realizes the clean range condition.
This witness is deliberately too weak to correct the first symbol.
Unitary letters and waits alone cannot realize even this condition.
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

variable (W : SetUp Q)

theorem target_letters : Letters (alphabet W) W := by
  intro g
  exact ⟨Instruction.apply g, Alphabet.Represents.own (alphabet W) (Instruction.apply g)⟩

private def removeEmpty : one ≃ side one start where
  toFun x := Sum.inl x
  invFun := Sum.elim id Empty.elim
  left_inv x := rfl
  right_inv x := by cases x with
    | inl _ => rfl
    | inr a => exact Empty.elim a

private def rest : Script (alphabet W).clocked one one :=
  Net.gate (G := (alphabet W).clocked) () none

private def add : Script (alphabet W).clocked one (side one one) :=
  ((rest W).both (Net.gate (G := (alphabet W).clocked) () (some Instruction.fresh))).wires
    removeEmpty (Equiv.refl _)

private def remove : Script (alphabet W).clocked (side one one) one :=
  ((rest W).both (Net.gate (G := (alphabet W).clocked) () (some Instruction.discard))).wires
    (Equiv.refl _) removeEmpty

local instance rcUniquePair : Unique (Unit × Unit) where
  default := ((),())
  uniq _ := Subsingleton.elim _ _

def trailing : RangeWitness (alphabet W).clocked where
  sites := side one one
  longer := by decide
  encode := (add W).ideal.op ((),())
  gram := by
    have hh := KrausFamily.isTP_iff_effect_eq_one.mp (add W).ideal_tp
    change (∑ j : Unit × Unit, ((add W).ideal.op j)ᴴ * (add W).ideal.op j) = 1 at hh
    rw [Fintype.sum_unique] at hh
    exact hh
  correction := (remove W).thenDo (add W)
  range ρ _ _ := by
    refine ⟨(remove W).ideal.map ρ, ?_⟩
    rw [Script.ideal_then, LinearMap.comp_apply, KrausFamily.map_apply]
    change (∑ j : Unit × Unit, (add W).ideal.op j * (remove W).ideal.map ρ *
      ((add W).ideal.op j)ᴴ) = _
    rw [Fintype.sum_unique]
    rfl

theorem trailing_timed : (trailing W).correction.Timed :=
  ⟨⟨True.intro, True.intro, rfl⟩, ⟨True.intro, True.intro, rfl⟩⟩

theorem no_reset [Nontrivial Q] : IsEmpty (RangeWitness (source W)) := by
  constructor
  intro c
  apply c.nonunital
  refine (Net.balance (up := true) ?_ c.correction).2 rfl
  intro g
  refine ⟨(congrArg (fun A : Ports => Fintype.card A) (source_fixed W g)).ge, fun _ => ?_⟩
  rcases g with _ | u
  · change (Alphabet.idle Q).map 1 = 1
    simp [Alphabet.idle, KrausFamily.map_single]
  change (KrausFamily.single u.val.val).map 1 = 1
  rw [KrausFamily.map_single, Matrix.mul_one]
  exact u.val.property.2

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
