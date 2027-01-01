/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Rounding

/-!
# Simultaneous division of payload and edge count

First choose `z` pairs of centers for internal triangles. The
remaining center pairs absorb almost all remaining edges in
multiples of `2x`. The two residuals are bounded by `2x` plus
the respective thresholds of the exact filling lemmas.
-/

namespace Symp.Checks.TripartiteLatin

/-- `g` is the payload left for the panel sites and the
extra triangles, `d` is the number of unfilled positions. -/
structure Allocation (k b x l w z m c g d : ℕ) : Prop extends Round k b x l w where
  shifts : z + m = l
  payload : k + 2 * w = b ^ 2 + 2 * x * z + g
  reserve : 54 ≤ g
  remaining : g ≤ 2 * x + 53
  count : x * (m + 2 * c + 1) + d = w
  space : 515 ≤ d
  leftover : d ≤ 2 * x + 514

variable {k b x l w z m c g d : ℕ}

namespace Round

variable (h : Round k b x l w)
include h

private theorem shifts_le (he : k + 2 * w = b ^ 2 + 2 * x * z + g) : z ≤ l := by
  have hx := h.size
  have h₂ : 120 * x ≤ x ^ 2 := by nlinarith only [Nat.mul_le_mul_right x hx]
  have hb := h.lists
  obtain ⟨hq, hf, hu⟩ := h.eqns
  by_contra! hn
  have hz := Nat.mul_le_mul_left x (show x ≤ 2 * z by have := h.even; omega)
  rcases h.high with hh | hh
  · nlinarith only [hz, he, hq, hb, hh, h.low, hu, hx, h₂, Nat.zero_le g]
  nlinarith only [hz, he, hq, hf, hb, hh, hx, h₂, Nat.zero_le g, Nat.zero_le b]

private theorem room (hm : z + m = l) (he : k + 2 * w = b ^ 2 + 2 * x * z + g)
    (hg : g ≤ 2 * x + 53) : x * (m + 1) + 515 ≤ w := by
  have hh : x * (2 * (z + m)) = x * x := by rw [hm, ← h.even]
  nlinarith only [h.eqns.1, h.low, h.lists, hh, he, hg, h.size]

/-- Allocate a main panel, leaving enough work of each kind
to apply the exact filling lemmas independently. -/
theorem allocate : ∃ z m c g d, Allocation k b x l w z m c g d := by
  have hx := h.size
  have hl := h.lower
  have hw := h.lists
  have he := h.even
  let q := k + 2 * w - b ^ 2 - 54
  let z := q / (2 * x)
  let g := q % (2 * x) + 54
  have hp : k + 2 * w = b ^ 2 + 2 * x * z + g := by
    have hh := Nat.div_add_mod q (2 * x)
    unfold z g
    unfold q at *
    omega
  have hg : 54 ≤ g ∧ g ≤ 2 * x + 53 := by
    have := Nat.mod_lt q (show 0 < 2 * x by omega)
    unfold g
    omega
  let m := l - z
  have hm : z + m = l := Nat.add_sub_of_le (h.shifts_le hp)
  let a := w - x * (m + 1) - 515
  have ha := h.room hm hp hg.2
  have hc := Nat.div_add_mod a (2 * x)
  have hd := Nat.mod_lt a (show 0 < 2 * x by omega)
  refine ⟨z, m, a / (2 * x), g, a % (2 * x) + 515, h, hm, hp, hg.1, hg.2, ?_,
    by omega, by omega⟩
  have hh : a + x * (m + 1) + 515 = w := by unfold a; omega
  nlinarith only [hh, hc]

end Round

theorem Allocation.account (h : Allocation k b x l w z m c g d) :
    3 * x ^ 2 + 12 * x * (z + c) + 6 * d + 9 * g = area k b + 2 * x := by
  have hh : x * (2 * (z + m)) = x * x := by rw [h.shifts, ← h.even]
  nlinarith only [h.eqns.1, h.eqns.2.1, h.payload, h.lists, h.count, hh]

end Symp.Checks.TripartiteLatin
