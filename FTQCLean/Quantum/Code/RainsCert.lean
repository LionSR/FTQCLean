/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.RainsLHS
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Rains' certificate for every `t`: the coefficients of `(1 − X²)^{−(2t+1)}`

* `coeff_invOneSubSq`: `[X^{2l}] (1 − X²)^{−(2t+1)} = C(2t + l, 2t)`, and the odd coefficients
  are `0`.
-/

open Finset PowerSeries

namespace PowerSeries

theorem invOneSubSq_eq (t : ℕ) :
    ((1 - X ^ 2 : ℚ⟦X⟧) ^ (2 * t + 1))⁻¹ = expand 2 two_ne_zero ((mk 1 : ℚ⟦X⟧) ^ (2 * t + 1)) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp), ← expand_X, ← map_one (expand 2 two_ne_zero),
    ← map_sub, ← map_pow, ← map_mul, ← mul_pow, mk_one_mul_one_sub_eq_one, one_pow, map_one]
  exact two_ne_zero

theorem coeff_invOneSubSq (t r : ℕ) :
    coeff r (((1 - X ^ 2 : ℚ⟦X⟧) ^ (2 * t + 1))⁻¹) =
      if 2 ∣ r then ((2 * t + r / 2).choose (2 * t) : ℚ) else 0 := by
  rw [invOneSubSq_eq, coeff_expand, mk_one_pow_eq_mk_choose_add, coeff_mk]

end PowerSeries
