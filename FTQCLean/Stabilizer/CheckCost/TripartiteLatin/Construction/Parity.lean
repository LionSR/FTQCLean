/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Plain
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Rectangles

/-!
# An odd edge list from six vertices

Use two disjoint triangles in the panel with three parts of
size two. The other six edges form a cycle, so alternating
edges give two lists of length three. Adding this panel
removes a parity restriction on the width of the board.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

namespace Parity

open Plain

def x (b : Bool) : Fin 3 → V Bool := ![part 0 b, part 1 b, part 0 (!b)]
def y (b : Bool) : Fin 3 → V Bool := ![part 1 (!b), part 2 (!b), part 2 b]

def pairs : Pairs (Fin 3 × Bool) Empty (Fin 3) where
  x := x
  y := y
  apart := by decide +kernel
  simple := by unfold Injective; decide +kernel
  balance := by
    rintro (⟨i, b⟩ | ⟨_, t⟩)
    · fin_cases i <;> cases b <;> decide +kernel
    cases t

def triple (b : Bool) : Trio (V Bool) := (part 0 b, part 1 b, part 2 b)

def layout : Layout pairs Unit Bool where
  blocks := Plain.block (Y := Bool) (by decide)
  extra := triple
  two := by decide +kernel
  simple := by unfold Injective; decide +kernel
  apart := by decide +kernel
  tally f := by
    simp [Plain.block, total_eq, Fin.sum_univ_three,
      pairs, x, y, triple, corners_eq]
    ac_rfl

end Parity

namespace Component

theorem odd : Component 6 0 3 1 2 6 :=
  ⟨Fin 3 × Bool, Empty, Fin 3, Unit, Bool, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, _, Parity.layout,
    by simp, rfl, Fintype.card_fin _, rfl, rfl,
    by simp [Layout.price, Parity.layout, Plain.block, Plain.price]⟩

/-- Correct either parity of the residual edge count with
two or three panels, using at most two internal triangles. -/
theorem correct {w : ℕ} (hw : 515 ≤ w) :
    ∃ h j r, Component h 0 w j r h ∧ h ≤ 6 * (w / 2).sqrt + 20 ∧ j ≤ 3 ∧ r ≤ 2 := by
  rcases Nat.mod_two_eq_zero_or_one w with he | he
  · obtain ⟨h, hh, hc⟩ := even (m := w / 2) (by omega)
    rw [show 2 * (w / 2) = w by omega] at hc
    exact ⟨_, _, _, hc, by omega, by decide, by decide⟩
  obtain ⟨h, hh, hc⟩ := even (m := w / 2 - 1) (by omega)
  have hp := hc.add odd
  rw [show 2 * (w / 2 - 1) + 3 = w by omega] at hp
  have := Nat.sqrt_le_sqrt (Nat.sub_le (w / 2) 1)
  exact ⟨_, _, _, hp, by omega, by decide, by decide⟩

end Component

end Symp.Checks.TripartiteLatin
