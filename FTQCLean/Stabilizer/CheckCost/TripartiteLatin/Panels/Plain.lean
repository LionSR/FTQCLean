/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Combine
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Three equal classes of heavy centers

Every cut has size twice the class size, so a panel with
parts of size two already gives three distinct large labels.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

namespace Plain

abbrev V (Y : Type*) := Hub (Fin 3 × Y) Empty

variable {Y : Type*}

def part (i : Fin 3) : Y ↪ V Y := ⟨fun y => .inl (i, y), by intro x y; simp⟩

@[simp] theorem part_apply (i : Fin 3) (y : Y) : part i y = .inl (i, y) := rfl

variable [Fintype Y]

def panel (Y : Type*) [Fintype Y] : Piece (V Y) :=
  ⟨univ.map (part 0), univ.map (part 1), univ.map (part 2)⟩

theorem valid : (panel Y).Valid := by
  refine ⟨disjoint_left.mpr ?_, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  all_goals
    intro x hx hy
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    obtain ⟨b, _, he⟩ := mem_map.mp hy
    norm_num at he

variable [DecidableEq Y]

theorem large (h : 2 ≤ Fintype.card Y) (i : Fin 3) : 4 ≤ #((panel Y).cuts i) := by
  obtain ⟨hab, hac, hbc⟩ := valid (Y := Y)
  fin_cases i
  · change 4 ≤ #((panel Y).a ∪ (panel Y).c)
    rw [card_union_of_disjoint hac]
    simp only [panel, card_map, card_univ]
    omega
  · change 4 ≤ #((panel Y).b ∪ (panel Y).c)
    rw [card_union_of_disjoint hbc]
    simp only [panel, card_map, card_univ]
    omega
  · change 4 ≤ #((panel Y).a ∪ (panel Y).b)
    rw [card_union_of_disjoint hab]
    simp only [panel, card_map, card_univ]
    omega

theorem inj (h : 2 ≤ Fintype.card Y) : Injective (panel Y).cuts := by
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Y by omega)
  intro i j he
  have h₀ := congrArg (part 0 x ∈ ·) he
  have h₁ := congrArg (part 1 x ∈ ·) he
  fin_cases i <;> fin_cases j <;> first | rfl |
    (norm_num [Piece.cuts, panel] at h₀; done) | norm_num [Piece.cuts, panel] at h₁

def block (h : 2 ≤ Fintype.card Y) : Heavy (V Y) Unit :=
  ⟨fun _ => panel Y, fun _ => valid, fun _ => large h,
    fun _ _ he => Prod.ext (Subsingleton.elim _ _) (inj h he)⟩

omit [DecidableEq Y] in
theorem price : (panel Y).price = 3 * Fintype.card Y := by
  simp only [panel, Piece.price, card_map, card_univ]
  omega

omit [DecidableEq Y] in
theorem total_eq (f : V Y → V Y → F2) :
    total (panel Y) f = (∑ x, ∑ y, f (part 0 x) (part 1 y)) +
      (∑ x, ∑ z, f (part 0 x) (part 2 z)) + ∑ y, ∑ z, f (part 1 y) (part 2 z) := by
  simp only [total, panel, sum_map]

end Plain

theorem corners_eq {V : Type*} (x y z : V) (f : V → V → F2) :
    corners (x, y, z) f = f x z + f y z + f x y := by
  rw [corners, Fin.sum_univ_three]
  rfl

end Symp.Checks.TripartiteLatin
