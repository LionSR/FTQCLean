/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Once

/-!
# Source volume and peak space of the preparation and extraction layers
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Stored

theorem bounded_space (hg : G.Bounded k) (u : Net G J A B) :
    u.space ≤ k * u.events.length := by
  induction u with
  | gate _ g => rw [Net.space, Net.events, List.length_singleton, mul_one]; exact (hg g).2
  | thenDo _ _ h l =>
    rw [Net.space, Net.events, List.length_append, Nat.mul_add]
    exact max_le (h.trans (Nat.le_add_right _ _)) (l.trans (Nat.le_add_left _ _))
  | both _ _ h l =>
    rw [Net.space, Net.events, List.length_append, Nat.mul_add]
    exact Nat.add_le_add h l
  | wires _ _ _ h => exact h

variable (x : Q) [Nonempty A] (u : Net G J A B)

theorem program_space : (program x u).space ≤ u.space * Fintype.card Q := by
  let _ : Nonempty Q := ⟨x⟩
  have hp : 1 ≤ Fintype.card Q := Fintype.card_pos
  have ha : (prepare G x A).space = Fintype.card A * Fintype.card Q := by
    refine ((spread (initGate G x) A).width).trans ?_
    have he : Fintype.card start = 0 := by decide
    change Fintype.card A * max (Fintype.card start) (Fintype.card Q) = _
    rw [he, max_eq_right (Nat.zero_le _)]
  have hb : (measure G x A).space = Fintype.card A * Fintype.card Q := by
    refine ((spread (readGate G x) A).width).trans ?_
    have he : Fintype.card one = 1 := by decide
    change Fintype.card A * max (Fintype.card Q) (Fintype.card one) = _
    rw [he, max_eq_left hp]
  rw [program, first, rest, Net.space, Net.space, Net.space_index, Net.space_index,
    Net.space_index, (includeNet_clock _ _).space, ha, hb]
  have h := Nat.mul_le_mul_right (Fintype.card Q) (Entrance.input_space u)
  exact max_le h (max_le h (Nat.le_mul_of_pos_right _ hp))

omit [Nonempty A] in
theorem labels_volume [Fintype J] (hg : G.Bounded k) (hn : u.Numbered) :
    Fintype.card (Labels A J) + Fintype.card B ≤ u.events.length * (3 * k + 1) := by
  have ha := (Entrance.input_space u).trans (bounded_space hg u)
  have hb := (Net.output_space u).trans (bounded_space hg u)
  change Fintype.card ((A × Unit) ⊕ ((A × Unit) ⊕ J)) + Fintype.card B ≤ _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_unit, Nat.mul_one, ← hn.count]
  calc
    _ ≤ k * u.events.length + (k * u.events.length + u.events.length) +
        k * u.events.length := by omega
    _ = _ := by ring

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
