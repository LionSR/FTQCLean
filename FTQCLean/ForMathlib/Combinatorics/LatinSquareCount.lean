/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.LatinRectangle
import FTQCLean.ForMathlib.Combinatorics.Bregman

/-!
# An upper bound on the number of Latin squares

The number `L(n)` of `n × n` Latin squares satisfies `L(n) ≤ ∏_{m=1}^{n} (m!)^(n/m)`.

A `k × n` Latin rectangle extends to a `(k+1) × n` one by a new row `σ` with `σ j` missing from
column `j` for each `j`. These rows are the perfect matchings of the matrix whose `j`-th row
support is the set of `n - k` symbols missing from column `j`. Brégman's theorem bounds their
number by `((n - k)!)^(n/(n-k))`. Multiplying over `k` gives the bound.

## Main results

* `LatinRectangle.isLatin_snoc_iff`: a new row keeps the rectangle Latin iff it is a permutation
  avoiding each column's symbols.
* `LatinRectangle.card_rects_succ`: the row-by-row count.
* `LatinRectangle.card_rects_le`: the bound for `k × n` rectangles.
* `LatinRectangle.card_latinSquares_le`: `L(n) ≤ ∏_{m=1}^{n} (m!)^(n/m)`.

## References

* J. H. van Lint and R. M. Wilson, *A Course in Combinatorics*, Ch. 17.
-/

open Finset Function Real

namespace LatinRectangle

variable {n : ℕ}

instance (k : ℕ) : DecidablePred (IsLatin (α := Fin n) (r := k)) := fun R => by
  unfold IsLatin
  infer_instance

/-- The `k × n` Latin rectangles on the symbols `Fin n`. -/
def rects (n k : ℕ) : Finset (Fin k → Fin n → Fin n) := univ.filter IsLatin

/-- The rows that extend a rectangle `R`. -/
def ext {k : ℕ} (R : Fin k → Fin n → Fin n) : Finset (Fin n → Fin n) :=
  univ.filter fun σ => Injective σ ∧ ∀ j, σ j ∈ missing R j

theorem isLatin_snoc_iff {k : ℕ} {R : Fin k → Fin n → Fin n} {σ : Fin n → Fin n} :
    IsLatin (Fin.snoc (α := fun _ => Fin n → Fin n) R σ) ↔
      IsLatin R ∧ Injective σ ∧ ∀ j, σ j ∈ missing R j := by
  constructor
  · intro h
    refine ⟨⟨fun i => ?_, fun j => ?_⟩, ?_, fun j => ?_⟩
    · simpa using h.1 (Fin.castSucc i)
    · intro i i' hii
      have := h.2 j (a₁ := Fin.castSucc i) (a₂ := Fin.castSucc i') (by simpa using hii)
      exact Fin.castSucc_injective _ this
    · simpa using h.1 (Fin.last k)
    · simp only [missing, mem_filter, mem_univ, true_and]
      intro i hi
      have := h.2 j (a₁ := Fin.castSucc i) (a₂ := Fin.last k) (by simpa using hi)
      exact (Fin.castSucc_lt_last i).ne this
  · rintro ⟨hR, hσ, hm⟩
    refine isLatin_snoc hR hσ fun i j => ?_
    have := hm j
    simp only [missing, mem_filter, mem_univ, true_and] at this
    exact this i

/-- **Row-by-row count.** -/
theorem card_rects_succ (k : ℕ) : #(rects n (k + 1)) = ∑ R ∈ rects n k, #(ext R) := by
  simp only [rects, ext, card_filter]
  rw [← (Fin.snocEquiv fun _ => Fin n → Fin n).sum_comp, Fintype.sum_prod_type, sum_comm]
  simp only [Fin.snocEquiv_apply, isLatin_snoc_iff]
  rw [sum_filter]
  refine sum_congr rfl fun R _ => ?_
  by_cases h : IsLatin R <;> simp [h]

/-- Rows extending `R` correspond to perfect matchings of the availability matrix. -/
theorem card_ext {k : ℕ} (R : Fin k → Fin n → Fin n) :
    #(ext R) = #(Bregman.perfect (missing R)) := by
  rw [← card_image_of_injective (Bregman.perfect (missing R))
    (Equiv.coe_fn_injective (α := Fin n) (β := Fin n))]
  congr 1
  ext σ
  simp only [ext, Bregman.perfect, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨hσ, hm⟩
    have hbij : Bijective σ := Finite.injective_iff_bijective.1 hσ
    exact ⟨Equiv.ofBijective σ hbij, hm, rfl⟩
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ.injective, hτ⟩

theorem card_ext_le {k : ℕ} {R : Fin k → Fin n → Fin n} (hR : IsLatin R) :
    (#(ext R) : ℝ) ≤ ((n - k).factorial : ℝ) ^ ((n : ℝ) / (n - k : ℕ)) := by
  rw [card_ext]
  refine (Bregman.card_perfect_le _).trans (le_of_eq ?_)
  simp_rw [card_missing hR, Fintype.card_fin]
  rw [prod_const, card_univ, Fintype.card_fin, ← rpow_natCast, ← rpow_mul (by positivity)]
  congr 1
  ring

/-- The number of `k × n` Latin rectangles is at most `∏_{i<k} ((n-i)!)^(n/(n-i))`. -/
theorem card_rects_le (k : ℕ) :
    (#(rects n k) : ℝ) ≤ ∏ i ∈ range k, ((n - i).factorial : ℝ) ^ ((n : ℝ) / (n - i : ℕ)) := by
  induction k with
  | zero =>
    simp only [range_zero, prod_empty, Nat.cast_le_one]
    exact (card_le_univ _).trans (by simp)
  | succ k ih =>
    rw [card_rects_succ, prod_range_succ]
    push_cast
    calc ∑ R ∈ rects n k, (#(ext R) : ℝ)
        ≤ ∑ _R ∈ rects n k, ((n - k).factorial : ℝ) ^ ((n : ℝ) / (n - k : ℕ)) :=
          sum_le_sum fun R hR => card_ext_le (mem_filter.1 hR).2
      _ = #(rects n k) * ((n - k).factorial : ℝ) ^ ((n : ℝ) / (n - k : ℕ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (by positivity)

/-- **Latin squares.** `L(n) ≤ ∏_{m=1}^{n} (m!)^(n/m)`. -/
theorem card_latinSquares_le :
    (#(rects n n) : ℝ) ≤ ∏ m ∈ range n, ((m + 1).factorial : ℝ) ^ ((n : ℝ) / (m + 1 : ℕ)) := by
  refine (card_rects_le n).trans (le_of_eq ?_)
  rw [← prod_range_reflect]
  refine prod_congr rfl fun m hm => ?_
  have hm' : m < n := mem_range.1 hm
  have : n - (n - 1 - m) = m + 1 := by omega
  rw [this]

end LatinRectangle
