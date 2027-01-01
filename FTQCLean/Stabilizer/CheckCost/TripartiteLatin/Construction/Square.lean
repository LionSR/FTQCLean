/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Plain

/-!
# Square increments without further check rows

A full Latin square of order `q` on `3q` existing centers
contributes `q²+1` logical qubits. Its additional charge above
the baseline is exactly `3q−3` in the layout calculation.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

namespace Plain

variable (Y : Type*) [DecidableEq Y]

def vacant : Pairs (Fin 3 × Y) Empty Empty where
  x _ := Empty.elim
  y _ := Empty.elim
  apart _ w := w.elim
  simple := by rintro ⟨_, w⟩; cases w
  balance := by
    rintro (v | ⟨b, x⟩)
    · simp [bias]
    cases x

variable {Y} [AddCommGroup Y]

def cell (w : Y × Y) : Trio (V Y) :=
  (part 0 w.1, part 1 w.2, part 2 (w.1 + w.2))

theorem simple : Injective (fun z : (Y × Y) × Fin 3 => ends (sides (cell z.1) z.2)) := by
  rintro ⟨⟨x, y⟩, i⟩ ⟨⟨u, v⟩, j⟩ he
  fin_cases i <;> fin_cases j <;> norm_num [ends_eq, cell, sides] at he
  all_goals obtain ⟨he, he'⟩ := he; subst_vars; simp_all

variable [Fintype Y]

omit [DecidableEq Y] in
theorem tally (f : V Y → V Y → F2) :
    total (panel Y) f = ∑ w, corners (cell w) f := by
  have hl (x : Y) : (∑ y, f (part 0 x) (part 2 (x + y))) =
      ∑ z, f (part 0 x) (part 2 z) :=
    Equiv.sum_comp (Equiv.addLeft x) (fun z => f (part 0 x) (part 2 z))
  have hr (y : Y) : (∑ x, f (part 1 y) (part 2 (x + y))) =
      ∑ z, f (part 1 y) (part 2 z) :=
    Equiv.sum_comp (Equiv.addRight y) (fun z => f (part 1 y) (part 2 z))
  rw [total_eq, Fintype.sum_prod_type]
  simp only [cell, corners_eq, sum_add_distrib, hl]
  rw [sum_comm (f := fun x y => f (part 1 y) (part 2 (x + y)))]
  simp only [hr]
  ac_rfl

def square (h : 2 ≤ Fintype.card Y) : Layout (vacant Y) Unit (Y × Y) where
  blocks := block h
  extra := cell
  two w i := by apply ends_size; fin_cases i <;> norm_num [sides, cell]
  simple := simple
  apart _ _ _ w := w.elim
  tally f := by
    simpa [block] using tally f

end Plain

theorem Component.square {q : ℕ} (hq : 2 ≤ q) :
    Component (3 * q) 0 0 1 (q ^ 2) (3 * q) := by
  let : NeZero q := ⟨by omega⟩
  have hh : 2 ≤ Fintype.card (Fin q) := by simpa
  refine ⟨Fin 3 × Fin q, Empty, Empty, Unit, Fin q × Fin q, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    Plain.square hh, ?_, Fintype.card_empty, Fintype.card_empty, Fintype.card_unit, ?_, ?_⟩
  · simp
  · simp [sq]
  simp [Layout.price, Plain.square, Plain.block, Plain.price]

end Symp.Checks.TripartiteLatin
