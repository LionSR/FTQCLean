/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Basic

/-!
# Overlapping the three track windows

The common site consumes all `3b+1` slots. It reserves `i` for
the first axis, `b+j` for the second and `2b+z` for each symbol.
A cyclic shift on the first axis leaves two holes in every
column. Compress those slots to make room for the second-axis
reservations. The overlap preserves the order at every cell.
-/

namespace PauliReadout.PairedLatin

variable {b i j k z : ℕ}

/-- The first-axis tick of a cell. -/
def first (b i j : ℕ) := if i + j < b then i + j + 2 else i + j - b

/-- Translate a first-axis tick into a second-axis tick. -/
def move (b j t : ℕ) :=
  if t < j then b - 1 + t else if t = j + 2 then b - 1 + j else b - 2 + t

def second (b i j : ℕ) := move b j (first b i j)

/-- Within the final window the shift needs only one hole. -/
def finalSlot (b z i : ℕ) := 2 * b + if z + i < b then z + i + 1 else z + i - b

theorem first_bound (hi : i < b) (hj : j < b) :
    first b i j ≤ b + 1 ∧ first b i j ≠ i ∧ first b i j ≠ i + 1 ∧
      first b i j ≠ j ∧ first b i j ≠ j + 1 := by
  unfold first
  split <;> omega

theorem first_inj (hj : j < b) (hk : k < b) (he : first b i j = first b i k) :
    j = k := by
  unfold first at he
  split_ifs at he <;> omega

theorem second_bound (hb : 4 ≤ b) (hi : i < b) (hj : j < b) :
    b - 2 < second b i j ∧ second b i j < 2 * b ∧ second b i j ≠ b + j ∧
      first b i j < second b i j := by
  have := first_bound hi hj
  unfold second move
  split_ifs <;> omega

theorem second_inj (hb : 4 ≤ b) (hi : i < b) (hj : j < b) (hk : k < b)
    (he : second b i j = second b k j) : i = k := by
  have := first_bound hi hj
  have := first_bound hk hj
  have hh : first b i j = first b k j := by
    unfold second move at he
    split_ifs at he <;> omega
  unfold first at hh
  split_ifs at hh <;> omega

theorem final_bound (hz : z ≤ b) (hi : i < b) :
    2 * b ≤ finalSlot b z i ∧ finalSlot b z i ≤ 3 * b ∧ finalSlot b z i ≠ 2 * b + z := by
  unfold finalSlot
  split <;> omega

theorem final_inj (hi : i < b) (hj : j < b) (he : finalSlot b z i = finalSlot b z j) :
    i = j := by
  unfold finalSlot at he
  split_ifs at he <;> omega

end PauliReadout.PairedLatin
