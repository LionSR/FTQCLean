/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.ZMod.Basic

/-!
# The Oddtown theorem

**Theorem** (`card_le`, Berlekamp 1969). If `A₁, …, A_m ⊆ [n]` have odd sizes and pairwise even
intersections, then `m ≤ n`.

**Proof** (the linear algebra method). The characteristic vectors `vᵢ ∈ 𝔽₂ⁿ` satisfy
`vᵢ · vⱼ = |Aᵢ ∩ Aⱼ| mod 2 = δᵢⱼ`, so they are linearly independent: dotting a relation
`∑ cᵢ vᵢ = 0` with `vⱼ` gives `cⱼ = 0`.

* `dot_indicator`: `1_A · 1_B = |A ∩ B|` in `𝔽₂`;
* `linearIndependent`, `card_le`.

## References

* E. R. Berlekamp, *On subsets with intersections of even cardinality*, Canad. Math. Bull. 12
  (1969).
* L. Babai and P. Frankl, *Linear Algebra Methods in Combinatorics*, §1.1.
-/

open Finset

namespace Oddtown

variable {n m : ℕ}

/-- The characteristic vector in `𝔽₂ⁿ`. -/
def ind (A : Finset (Fin n)) : Fin n → ZMod 2 := fun x => if x ∈ A then 1 else 0

theorem dot_indicator (A B : Finset (Fin n)) : ind A ⬝ᵥ ind B = (#(A ∩ B) : ZMod 2) := by
  simp only [dotProduct, ind, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, ← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext x
  simp [and_comm]

theorem linearIndependent (A : Fin m → Finset (Fin n)) (hodd : ∀ i, Odd #(A i))
    (heven : ∀ i j, i ≠ j → Even #(A i ∩ A j)) : LinearIndependent (ZMod 2) (fun i => ind (A i))
    := by
  have hdot : ∀ i j, ind (A i) ⬝ᵥ ind (A j) = if i = j then 1 else 0 := by
    intro i j
    rw [dot_indicator]
    by_cases hij : i = j
    · subst hij
      rw [inter_self, ite_eq_left rfl]
      exact (ZMod.natCast_eq_one_iff_odd).2 (hodd i)
    · rw [ite_eq_right hij]
      exact (ZMod.natCast_eq_zero_iff_even).2 (heven i j hij)
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have := congrArg (fun v => v ⬝ᵥ ind (A j)) hc
  simp only [sum_dotProduct, smul_dotProduct, hdot, smul_eq_mul, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true, zero_dotProduct] at this
  exact this

/-- **The Oddtown theorem**. -/
theorem card_le (A : Fin m → Finset (Fin n)) (hodd : ∀ i, Odd #(A i))
    (heven : ∀ i j, i ≠ j → Even #(A i ∩ A j)) : m ≤ n := by
  have := LinearIndependent.fintype_card_le_finrank (linearIndependent A hodd heven)
  simpa using this

end Oddtown
