/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.DigitPress.Tape
import FTQCLean.FT.AharonovBenOr.Computation.Press.Realization

/-!
# The marked script describes every relay in the bank
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace DigitPress

open CircuitCode FinitePrecision.BitTime

variable {E : Ports} {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Stored Press

theorem relay_script (x : Q) (p : Plan t) :
    Fintype.card (p.relay x).pins = copies t ∧
    ∃ a : (p.relay x).pins → ℕ,
      Spells (flag (p.relay x).circuit true) a (position one) (tape x t) := by
  induction p with
  | start i =>
    have hp : prior (i.val + 1) = 0 := by unfold prior; omega
    have hd : digit (i.val + 1) = i := by apply Fin.ext; simp only [digit]; omega
    have hc : copies (i.val + 1) = 1 := by
      rw [copies, show i.val + 1 = 0 * 3 + (i.val + 1) by omega, frame_eq]
      simp only [pinch, Nat.zero_mul, Nat.zero_add, hp, decide_true, ite_true]
    have ht : tape x (i.val + 1) = small x i := by
      rw [tape, show i.val + 1 = 0 * 3 + (i.val + 1) by omega, frame_eq]
      simp only [update, Nat.zero_mul, Nat.zero_add, hp, hd, decide_true, ite_true]
    rw [hc, ht]
    exact ⟨Fintype.card_unit, position one, specified _ (natural_order one) (natural_order one)⟩
  | @more t p i ih =>
    obtain ⟨hc, a, ha⟩ := ih
    have hp : prior (t * 3 + (i.val + 1)) = t := by unfold prior; omega
    have hd : digit (t * 3 + (i.val + 1)) = i := by
      apply Fin.ext
      simp only [digit]
      omega
    have ht := (plan_positive p).ne'
    constructor
    · change Fintype.card ((p.relay x).pins × Fin 5) = _
      rw [Fintype.card_prod, Fintype.card_fin, hc, copies, frame_eq]
      simp only [pinch, hp, ht, decide_false, Bool.false_eq_true, ite_false]
    rw [tape, frame_eq]
    simp only [update, hp, ht, hd, decide_false, Bool.false_eq_true, ite_false]
    refine ⟨CircuitCode.blocksOf Cell a, ?_⟩
    change Spells (flag (((book x).grow (p.relay x).circuit).index Sum.inl |>.thenDo
      ((pad (shrink x) i).index Sum.inr)) true) _ _ _
    rw [flag, flag_index, flag_index, flag_grow]
    exact ((grow_file (marked (book x)) ha).index _).seq
      ((specified (flag (pad (shrink x) i) false) ((natural_order one).blocks Cell)
        (natural_order one)).index _)

theorem memory_script (x : Q) (ht : 0 < t) :
    let z := Selector.memory x t ht
    Fintype.card z.pins = copies t ∧
    ∃ a : z.pins → ℕ, Spells (flag z.circuit true) a (position one) (tape x t) :=
  relay_script x (plan_at t ht).some

end DigitPress

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
