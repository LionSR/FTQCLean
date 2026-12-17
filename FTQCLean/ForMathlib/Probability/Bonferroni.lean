/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The Bonferroni inequalities

Let `A i` (`i ∈ ι`) be events in a finite space with nonnegative weights `w`, write
`P(E) = ∑_{x ∈ E} w x`, and let `S k = ∑_{|I| = k} P(⋂_{i ∈ I} A i)`. The truncated
inclusion–exclusion sums `Σ_K = S 1 - S 2 + ⋯ ± S K` alternately over- and under-estimate
`P(⋃ A i)`.

* `Bonferroni.remainder`: the exact error term
  `P(⋃ A) - Σ_K = (-1)^K ∑_{x ∈ ⋃ A} w x · C(m x - 1, K)`, where `m x` is the number of events
  containing `x`.
* `Bonferroni.bonferroni`: `0 ≤ (-1)^K (P(⋃ A) - Σ_K)`; that is, `P(⋃ A) ≤ Σ_K` for odd `K` and
  `Σ_K ≤ P(⋃ A)` for even `K` (Bonferroni 1936).
* `Bonferroni.inclusion_exclusion`: equality once `K ≥ |ι|`.
* `Bonferroni.union_le_sum`, `Bonferroni.sum_sub_le_union`: the union bound and its second-order
  converse `S 1 - S 2 ≤ P(⋃ A)`.

The proof is pointwise: `x` contributes `C(m, k)` to `S k`, and
`∑_{k < K} (-1)^k C(m, k + 1) = 1 - (-1)^K C(m - 1, K)` for `m ≥ 1`.

## References

* C. E. Bonferroni, *Teoria statistica delle classi e calcolo delle probabilità* (1936).
-/

open Finset

namespace Bonferroni

/-- Partial alternating sums of binomial coefficients. -/
theorem alt_sum_choose (m K : ℕ) :
    ∑ k ∈ range K, (-1 : ℝ) ^ k * (m + 1).choose (k + 1) = 1 - (-1) ^ K * m.choose K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ', pow_succ]
    push_cast
    ring

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  (A : ι → Finset α) (w : α → ℝ)

/-- The events containing `x`. -/
def M (x : α) : Finset ι := univ.filter fun i => x ∈ A i

/-- `P(E) = ∑_{x ∈ E} w x`. -/
def P (E : Finset α) : ℝ := ∑ x ∈ E, w x

/-- `S k = ∑_{|I| = k} P(⋂_{i ∈ I} A i)`. -/
def S (k : ℕ) : ℝ :=
  ∑ I ∈ univ.powersetCard k, P w (univ.filter fun x => ∀ i ∈ I, x ∈ A i)

/-- The union of the events. -/
def U : Finset α := univ.filter fun x => ∃ i, x ∈ A i

/-- The truncated inclusion–exclusion sum `S 1 - S 2 + ⋯ + (-1)^(K+1) S K`. -/
def sigma (K : ℕ) : ℝ := ∑ k ∈ range K, (-1) ^ k * S A w (k + 1)

theorem S_eq (k : ℕ) : S A w k = ∑ x, w x * (#(M A x)).choose k := by
  simp only [S, P, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have : (univ.powersetCard k).filter (fun I : Finset ι => ∀ i ∈ I, x ∈ A i) =
      (M A x).powersetCard k := by
    ext I
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, M]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun i hi => by simpa using h2 i hi, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun i hi => by simpa using h1 hi⟩
  rw [this, card_powersetCard]

omit [DecidableEq ι] in
theorem mem_U_iff (x : α) : x ∈ U A ↔ (M A x).Nonempty := by
  simp [U, M, Finset.Nonempty]

/-- **The exact Bonferroni remainder.** -/
theorem remainder (K : ℕ) :
    P w (U A) - sigma A w K = (-1) ^ K * ∑ x ∈ U A, w x * (#(M A x) - 1).choose K := by
  have hsig : sigma A w K = ∑ x, w x * ∑ k ∈ range K, (-1 : ℝ) ^ k * (#(M A x)).choose (k + 1) := by
    simp only [sigma, S_eq, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun k _ => by ring
  have hz : ∀ x ∉ U A, ∑ k ∈ range K, (-1 : ℝ) ^ k * (#(M A x)).choose (k + 1) = 0 := by
    intro x hx
    rw [mem_U_iff, not_nonempty_iff_eq_empty] at hx
    simp [hx]
  rw [hsig, ← sum_filter_add_sum_filter_not univ (· ∈ U A), filter_mem_eq_inter, univ_inter,
    sum_eq_zero (s := univ.filter (· ∉ U A)) fun x hx => by
      rw [hz x (mem_filter.1 hx).2, mul_zero], add_zero, P, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨m, hm⟩ : ∃ m, #(M A x) = m + 1 :=
    ⟨#(M A x) - 1, by have := ((mem_U_iff A x).1 hx).card_pos; omega⟩
  rw [hm, alt_sum_choose, Nat.add_sub_cancel]
  ring

/-- **The Bonferroni inequalities.** -/
theorem bonferroni (hw : ∀ x, 0 ≤ w x) (K : ℕ) : 0 ≤ (-1) ^ K * (P w (U A) - sigma A w K) := by
  rw [remainder, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  exact sum_nonneg fun x _ => mul_nonneg (hw x) (Nat.cast_nonneg _)

/-- **Inclusion–exclusion.** -/
theorem inclusion_exclusion {K : ℕ} (hK : Fintype.card ι ≤ K) : P w (U A) = sigma A w K := by
  have := remainder A w K
  rw [sum_eq_zero fun x hx => ?_, mul_zero, sub_eq_zero] at this
  · exact this
  · rw [Nat.choose_eq_zero_of_lt, Nat.cast_zero, mul_zero]
    have := card_le_univ (M A x)
    have := ((mem_U_iff A x).1 hx).card_pos
    omega

/-- **The union bound** `P(⋃ A) ≤ S 1`. -/
theorem union_le_sum (hw : ∀ x, 0 ≤ w x) : P w (U A) ≤ S A w 1 := by
  have := bonferroni A w hw 1
  simp only [sigma, sum_range_one, pow_zero, one_mul, pow_one, zero_add] at this
  linarith

/-- **Second-order Bonferroni** `S 1 - S 2 ≤ P(⋃ A)`. -/
theorem sum_sub_le_union (hw : ∀ x, 0 ≤ w x) : S A w 1 - S A w 2 ≤ P w (U A) := by
  have := bonferroni A w hw 2
  simp only [sigma, sum_range_succ, sum_range_zero, pow_zero, one_mul, pow_one, zero_add] at this
  norm_num at this
  linarith

end Bonferroni
