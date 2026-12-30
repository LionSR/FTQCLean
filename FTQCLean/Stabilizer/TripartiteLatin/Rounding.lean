/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Rounding the two widths of a shared panel

For a board of width `b`, the payload and the number of panel
edges give two quadratic constraints. Round the smaller of
the two roots down to the required residue. The gap of six
leaves room to adjust either parity of the edge count.
-/

namespace Symp.Checks.TripartiteLatin

/-- The range includes the full interval from `b²` to `(b+1)²-1`
and part of the interval preceding it. -/
structure Range (k b : ℕ) : Prop where
  large : 65536 ≤ b
  lower : 3 * b ^ 2 ≤ 3 * k + 2 * b + 1
  upper : 3 * k ≤ 3 * b ^ 2 + 6 * b

/-- Three times the first square constraint. -/
def quota (k b : ℕ) := 3 * k + 4 * b - 3 * b ^ 2

/-- Seven times the second square constraint. -/
def area (k b : ℕ) := 9 * k + 8 * b - 9 * b ^ 2

/-- The even panel width `x = 2l` and the list size `w`. -/
structure Round (k b x l w : ℕ) : Prop extends Range k b where
  size : 120 ≤ x
  even : x = 2 * l
  lists : b + x = 3 * w
  low : 3 * (x + 6) ^ 2 ≤ quota k b
  balanced : 7 * (x + 6) ^ 2 ≤ area k b
  high : quota k b < 3 * (x + 12) ^ 2 ∨ area k b < 7 * (x + 12) ^ 2

variable {k b x l w : ℕ}

theorem Range.eqns (h : Range k b) :
    quota k b + 3 * b ^ 2 = 3 * k + 4 * b ∧
    area k b + 4 * b = 3 * quota k b ∧ quota k b ≤ 10 * b := by
  obtain ⟨_, _, _⟩ := h
  unfold quota area
  omega

theorem Range.round (h : Range k b) : ∃ x l w, Round k b x l w := by
  let y := min (quota k b / 3).sqrt (area k b / 7).sqrt
  obtain ⟨h₁, h₂, _⟩ := h.eqns
  have hb := h.large
  have hu := h.lower
  have hy : 131 ≤ y := le_min (Nat.le_sqrt.mpr (by omega)) (Nat.le_sqrt.mpr (by omega))
  let a := (y - 6) / 2
  let l := a - (a + 2 * b) % 3
  let x := 2 * l
  have hx : 120 ≤ x ∧ x + 6 ≤ y ∧ y ≤ x + 11 := by unfold x l a; omega
  have hw : b + x = 3 * ((b + x) / 3) := by unfold x l; omega
  refine ⟨x, l, _, h, hx.1, rfl, hw, ?_, ?_, ?_⟩
  · have := Nat.le_sqrt'.mp (hx.2.1.trans (min_le_left _ _))
    omega
  · have := Nat.le_sqrt'.mp (hx.2.1.trans (min_le_right _ _))
    omega
  have hh : y < x + 12 := by omega
  rcases min_lt_iff.mp hh with hh | hh
  · have := Nat.sqrt_lt'.mp hh
    exact Or.inl (by omega)
  have := Nat.sqrt_lt'.mp hh
  exact Or.inr (by omega)

namespace Round

variable (h : Round k b x l w)
include h

theorem width : 6 * x ≤ 11 * b.sqrt := by
  have h₁ := h.low.trans h.eqns.2.2
  have h₂ := Nat.lt_succ_sqrt' b
  by_contra! hn
  have h₃ : 11 * (b.sqrt + 1) ≤ 6 * (x + 6) := by omega
  nlinarith only [h₁, h₂, Nat.pow_le_pow_left h₃ 2, Nat.zero_le b]

end Round

end Symp.Checks.TripartiteLatin
