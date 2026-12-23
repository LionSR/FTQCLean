/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.CoherenceRIP

/-!
# Greedy selection in orthogonal matching pursuit

Orthogonal matching pursuit recovers a sparse `x` from `y = A x` by repeatedly choosing the
column most correlated with the current residual. Every residual has the form `A r` with `r`
supported on the support `S` of `x`, so correctness reduces to one statement about such
vectors.

* `inner_col_mulVec`: `⟨a_j, A r⟩ = ∑ₖ ⟨a_j, a_k⟩ r k`;
* `omp_selects_support` (**Tropp 2004**): if the columns have unit norm, coherence `μ` with
  `μ (2s - 1) < 1`, and `r ≠ 0` is supported on `S` with `#S ≤ s`, then some `j ∈ S` is
  strictly more correlated with `A r` than every `k ∉ S`. Hence each greedy step picks a
  correct column, and OMP finds the support in `s` steps.

## References

* J. Tropp, *Greed is good: algorithmic results for sparse approximation*, IEEE Trans.
  Inform. Theory 50 (2004).
-/

open Finset Matrix

namespace NullSpaceProperty

variable {m n : Type*} [Fintype m] [Fintype n]

theorem inner_col_mulVec (A : Matrix m n ℝ) (r : n → ℝ) (j : n) :
    ∑ i, A i j * (A *ᵥ r) i = ∑ k, gram A j k * r k := by
  simp only [mulVec, dotProduct, mul_sum, gram, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring

/-- **OMP picks a support column**. -/
theorem omp_selects_support {A : Matrix m n ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    (hdiag : ∀ j, gram A j j = 1) (hcoh : ∀ j k, j ≠ k → |gram A j k| ≤ μ) {s : ℕ}
    (hs : μ * (2 * s - 1) < 1) {S : Finset n} (hS : #S ≤ s) {r : n → ℝ}
    (hr : ∀ k ∉ S, r k = 0) (hr0 : r ≠ 0) :
    ∃ j ∈ S, ∀ k ∉ S, |∑ i, A i k * (A *ᵥ r) i| < |∑ i, A i j * (A *ᵥ r) i| := by
  classical
  have hSne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    exact hr0 (funext fun k => hr k (by simp [h]))
  obtain ⟨j, hjS, hjmax⟩ := exists_max_image S (fun k => |r k|) hSne
  have hrj : 0 < |r j| := by
    by_contra h
    push Not at h
    apply hr0
    funext k
    by_cases hk : k ∈ S
    · have := hjmax k hk
      have : |r k| = 0 := le_antisymm (by linarith) (abs_nonneg _)
      simpa using this
    · exact hr k hk
  have hsum_S : ∀ f : n → ℝ, ∑ k, f k * r k = ∑ k ∈ S, f k * r k := fun f => by
    rw [← sum_subset (subset_univ S)]
    intro k _ hk; rw [hr k hk, mul_zero]
  refine ⟨j, hjS, fun k hk => ?_⟩
  rw [inner_col_mulVec, inner_col_mulVec, hsum_S, hsum_S]
  have hS1 : (#S : ℝ) ≤ s := by exact_mod_cast hS
  -- upper bound off the support
  have hup : |∑ l ∈ S, gram A k l * r l| ≤ s * μ * |r j| := by
    calc _ ≤ ∑ l ∈ S, |gram A k l| * |r l| := by
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact sum_congr rfl fun l _ => abs_mul _ _
      _ ≤ ∑ _l ∈ S, μ * |r j| := by
          refine sum_le_sum fun l hl => ?_
          have hkl : k ≠ l := fun h => hk (h ▸ hl)
          exact mul_le_mul (hcoh k l hkl) (hjmax l hl) (abs_nonneg _) hμ
      _ = #S * (μ * |r j|) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ s * (μ * |r j|) := mul_le_mul_of_nonneg_right hS1 (by positivity)
      _ = _ := by ring
  -- lower bound on the support
  have hlow : (1 - (s - 1) * μ) * |r j| ≤ |∑ l ∈ S, gram A j l * r l| := by
    rw [← add_sum_erase _ _ hjS, hdiag, one_mul]
    have hrest : |∑ l ∈ S.erase j, gram A j l * r l| ≤ (s - 1) * μ * |r j| := by
      calc _ ≤ ∑ l ∈ S.erase j, |gram A j l| * |r l| := by
            refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            exact sum_congr rfl fun l _ => abs_mul _ _
        _ ≤ ∑ _l ∈ S.erase j, μ * |r j| := by
            refine sum_le_sum fun l hl => ?_
            exact mul_le_mul (hcoh j l (Ne.symm (ne_of_mem_erase hl)))
              (hjmax l (mem_of_mem_erase hl)) (abs_nonneg _) hμ
        _ = (#S - 1 : ℝ) * (μ * |r j|) := by
            rw [sum_const, nsmul_eq_mul, card_erase_of_mem hjS,
              Nat.cast_sub (one_le_card.mpr hSne)]
            simp
        _ ≤ (s - 1) * (μ * |r j|) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    have h2 : |r j| - |∑ l ∈ S.erase j, gram A j l * r l| ≤
        |r j + ∑ l ∈ S.erase j, gram A j l * r l| := by
      have := abs_sub_abs_le_abs_sub (r j) (-∑ l ∈ S.erase j, gram A j l * r l)
      rwa [abs_neg, sub_neg_eq_add] at this
    linarith
  have hgap : s * μ * |r j| < (1 - (s - 1) * μ) * |r j| := by
    have : s * μ < 1 - (s - 1) * μ := by linarith
    exact mul_lt_mul_of_pos_right this hrj
  linarith

end NullSpaceProperty
