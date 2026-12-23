/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Khintchine

/-!
# The Gale–Berlekamp switching game

An `m × n` array of lights `A i j = ±1` can be modified by flipping whole rows and whole
columns. The goal is to maximize `∑ᵢⱼ xᵢ A i j yⱼ` over signs `x`, `y`.

* `exists_row_signs`: for fixed column signs `y`, the best row signs achieve
  `∑ᵢ |∑ⱼ A i j yⱼ|`;
* `gale_berlekamp` (**probabilistic method**): if every row has `∑ⱼ A i j² = n` (e.g. a `±1`
  matrix), then some choice of signs achieves `√3 · ∑ᵢⱼ xᵢ A i j yⱼ ≥ m √n`.
  For square `n × n` arrays this is `≥ n^{3/2}/√3`, the correct order `Θ(n^{3/2})`.

**Proof.** Pick `y` uniformly. Each row sum `∑ⱼ A i j yⱼ` is a Rademacher sum with variance `n`,
so by Khintchine's inequality (`Khintchine.sigma_le_sqrt_three_mul`) its expected absolute
value is at least `√(n/3)`. Some `y` attains the average, and then `xᵢ = sign` of row `i`.

## References

* J. Spencer, *Ten Lectures on the Probabilistic Method*, Lecture 2.
* N. Alon, J. Spencer, *The Probabilistic Method*, §2.5.
-/

open Finset Khintchine

namespace GaleBerlekamp

variable {m n : ℕ}

/-- The best row signs for fixed column signs. -/
theorem exists_row_signs (A : Fin m → Fin n → ℝ) (y : Fin n → Bool) :
    ∃ x : Fin m → Bool,
      ∑ i, sgn (x i) * S (A i) y = ∑ i, |S (A i) y| := by
  refine ⟨fun i => decide (0 ≤ S (A i) y), sum_congr rfl fun i _ => ?_⟩
  by_cases h : 0 ≤ S (A i) y
  · simp [sgn, h, abs_of_nonneg h]
  · push Not at h
    simp [sgn, not_le.mpr h, abs_of_neg h]

/-- **The Gale–Berlekamp bound**. -/
theorem gale_berlekamp (A : Fin m → Fin n → ℝ) (hA : ∀ i, ∑ j, A i j ^ 2 = n) :
    ∃ (x : Fin m → Bool) (y : Fin n → Bool),
      m * Real.sqrt n ≤ Real.sqrt 3 * ∑ i, ∑ j, sgn (x i) * A i j * sgn (y j) := by
  have hrow : ∀ i, 2 ^ n * Real.sqrt n ≤ Real.sqrt 3 * ∑ y, |S (A i) y| := fun i => by
    simpa [hA i] using sigma_le_sqrt_three_mul (A i)
  have htot : ∑ _y : Fin n → Bool, (m * Real.sqrt n) ≤
      ∑ y : Fin n → Bool, Real.sqrt 3 * ∑ i, |S (A i) y| := by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum, sum_comm, mul_sum]
    push_cast
    calc (2 : ℝ) ^ n * (m * Real.sqrt n) = ∑ i : Fin m, 2 ^ n * Real.sqrt n := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun i _ => hrow i
  obtain ⟨y, -, hy⟩ := exists_le_of_sum_le univ_nonempty htot
  obtain ⟨x, hx⟩ := exists_row_signs A y
  refine ⟨x, y, ?_⟩
  have e : ∑ i, ∑ j, sgn (x i) * A i j * sgn (y j) = ∑ i, sgn (x i) * S (A i) y := by
    refine sum_congr rfl fun i _ => ?_
    rw [S, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [e, hx]
  exact hy

end GaleBerlekamp
