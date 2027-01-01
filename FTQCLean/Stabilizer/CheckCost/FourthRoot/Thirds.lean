/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Position

/-!
# A lower bound with three peaks between consecutive squares

Let `t = ⌊√k⌋`. Track `3(k-t²)` modulo `2t`. Each time the
remainder crosses `t/2`, the demand reaches `98t`. Even at
the minimum it is `56t`. No length or peak limit is imposed.
-/

namespace StabCode.Work

/-- The scaled offset within one third of a square interval. -/
def thirdOffset (k : ℕ) := (3 * (k - k.sqrt ^ 2)) % (2 * k.sqrt)

/-- Demand for the square of twice the excess above the leading price,
with allowance for the finite error. -/
def positionDemand (k : ℕ) :=
  56 * k.sqrt + 28 * min (3 * thirdOffset k) (2 * k.sqrt - thirdOffset k)

/-- Round `√(positionDemand k)/2` up exactly for a positive payload. -/
def positionRoot (k : ℕ) := ((positionDemand k - 1) / 4).sqrt + 1

variable {k t j u : ℕ}

theorem demand_bounds (k : ℕ) :
    56 * k.sqrt ≤ positionDemand k ∧ positionDemand k ≤ 98 * k.sqrt := by
  unfold positionDemand
  omega

/-- The adjacent descriptions agree at a common endpoint. -/
theorem demand_third (ht : k.sqrt = t)
    (hu : 3 * (k - t ^ 2) = 2 * (j * t) + u) (hw : u ≤ 2 * t) :
    positionDemand k = 56 * t + 28 * min (3 * u) (2 * t - u) := by
  have he : thirdOffset k = u % (2 * t) := by
    unfold thirdOffset
    rw [ht, hu, show 2 * (j * t) = (2 * t) * j by ring, Nat.mul_add_mod]
  rw [positionDemand, ht, he]
  rcases hw.eq_or_lt with rfl | hl
  · simp
  rw [Nat.mod_eq_of_lt hl]

theorem square_third (k : ℕ) :
    ∃ j u, j ≤ 2 ∧ 3 * (k - k.sqrt ^ 2) = 2 * (j * k.sqrt) + u ∧ u ≤ 2 * k.sqrt := by
  have := Nat.lt_succ_sqrt' k
  rw [Nat.succ_eq_add_one, add_sq] at this
  norm_num at this
  by_cases hl : 3 * (k - k.sqrt ^ 2) ≤ 2 * k.sqrt
  · exact ⟨0, 3 * (k - k.sqrt ^ 2), by decide, by simp, hl⟩
  by_cases hm : 3 * (k - k.sqrt ^ 2) ≤ 4 * k.sqrt
  · exact ⟨1, 3 * (k - k.sqrt ^ 2) - 2 * k.sqrt, by decide, by omega, by omega⟩
  exact ⟨2, 3 * (k - k.sqrt ^ 2) - 4 * k.sqrt, by decide, by omega, by omega⟩

/-- The same lower bound applies at all three positions, including
a possible rounding of the endpoints of the thirds. -/
theorem premium_thirds (hk : 65536 ≤ k.sqrt) :
    positionDemand k ≤ 4 * (slack k (premium k) - 180) ^ 2 := by
  obtain ⟨j, u, hj, hu, hw⟩ := square_third k
  rw [demand_third rfl hu hw]
  have := premium_position_shift hk hj
  omega

theorem root_square (k : ℕ) : positionDemand k ≤ 4 * positionRoot k ^ 2 := by
  have := Nat.lt_succ_sqrt' ((positionDemand k - 1) / 4)
  rw [Nat.succ_eq_add_one] at this
  unfold positionRoot
  omega

theorem root_le {p : ℕ} (hk : 0 < k.sqrt) (hp : positionDemand k ≤ 4 * p ^ 2) :
    positionRoot k ≤ p := by
  have := (demand_bounds k).1
  exact Nat.sqrt_lt'.mpr (by omega : (positionDemand k - 1) / 4 < p ^ 2)

/-- **Finite premium lower bound.** It retains the position-dependent
fourth-root term even after minimizing over all register lengths. -/
theorem premium_thirds_lower (hk : 65536 ≤ k.sqrt) :
    23 * k.sqrt + positionRoot k ≤ 3 * premium k + 180 := by
  have := root_le (by omega) (premium_thirds hk)
  unfold slack positionRoot at *
  omega

/-- In particular the earlier uniform additive constant `514`
in three times the premium drops to `180`. -/
theorem premium_uniform_lower (hk : 65536 ≤ k.sqrt) :
    23 * k.sqrt + (14 * k.sqrt - 1).sqrt + 1 ≤ 3 * premium k + 180 := by
  have := premium_thirds_lower hk
  have he := Nat.sqrt_le_sqrt (show 14 * k.sqrt - 1 ≤ (positionDemand k - 1) / 4
    by have := (demand_bounds k).1; omega)
  unfold positionRoot at *
  omega

end StabCode.Work
