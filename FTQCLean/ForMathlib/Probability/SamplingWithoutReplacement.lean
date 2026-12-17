/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Simple random sampling without replacement

A population of `N` units carries values `x : ι → ℝ`, with mean `μ` and variance
`σ² = (1/N) ∑ (xᵢ - μ)²`. A simple random sample is a uniformly random `n`-subset `s`, and
`S = ∑_{i ∈ s} xᵢ` is the sample total.

* `SRS.card_mem`, `SRS.card_mem_pair`: each unit lies in `C(N-1, n-1)` samples, each pair of
  distinct units in `C(N-2, n-2)`.
* `SRS.sum_total`: `∑ₛ S = C(N-1, n-1) ∑ xᵢ`; `SRS.mean` (**unbiasedness**): `𝔼 S = n μ`.
* `SRS.sum_total_sq`: `∑ₛ S² = C(N-1, n-1) ∑ xᵢ² + C(N-2, n-2) ((∑ xᵢ)² - ∑ xᵢ²)`.
* `SRS.var` (**finite population correction**):
  `𝔼 (S - n μ)² = n σ² (N - n) / (N - 1)`, so the sample mean has variance
  `(σ² / n) (N - n) / (N - 1)`.

## References

* W. G. Cochran, *Sampling Techniques*, 3rd ed., Wiley (1977), §2.
-/

open Finset

namespace SRS

variable {ι : Type*} [Fintype ι]

/-- The samples of size `n`. -/
def samples (ι : Type*) [Fintype ι] (n : ℕ) : Finset (Finset ι) := univ.powersetCard n

/-- The sample total. -/
def total (x : ι → ℝ) (s : Finset ι) : ℝ := ∑ i ∈ s, x i

theorem card_mem [DecidableEq ι] {n : ℕ} (hn : 1 ≤ n) (i : ι) :
    #((samples ι n).filter (i ∈ ·)) = (Fintype.card ι - 1).choose (n - 1) := by
  have := card_filter_powersetCard_subset {i} univ n (subset_univ _) (by simpa using hn)
  simp only [singleton_subset_iff, card_singleton, card_univ] at this
  exact this

theorem card_mem_pair [DecidableEq ι] {n : ℕ} (hn : 2 ≤ n) {i j : ι} (hij : i ≠ j) :
    #((samples ι n).filter (fun s => i ∈ s ∧ j ∈ s)) =
      (Fintype.card ι - 2).choose (n - 2) := by
  have h2 : #({i, j} : Finset ι) = 2 := card_pair hij
  have := card_filter_powersetCard_subset {i, j} univ n (subset_univ _) (by omega)
  simp only [insert_subset_iff, singleton_subset_iff, h2, card_univ] at this
  exact this

theorem sum_mem_eq [DecidableEq ι] (s : Finset ι) (g : ι → ℝ) :
    ∑ i ∈ s, g i = ∑ i, if i ∈ s then g i else 0 := by
  rw [sum_ite_mem, univ_inter]

/-- Exchange the sum over samples and over units. -/
theorem sum_sum_mem [DecidableEq ι] {n : ℕ} (f : ι → ℝ) :
    ∑ s ∈ samples ι n, ∑ i ∈ s, f i = ∑ i, #((samples ι n).filter (i ∈ ·)) * f i := by
  simp_rw [sum_mem_eq _ f]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem sum_total {n : ℕ} (hn : 1 ≤ n) (x : ι → ℝ) :
    ∑ s ∈ samples ι n, total x s = (Fintype.card ι - 1).choose (n - 1) * ∑ i, x i := by
  classical
  simp only [total, sum_sum_mem, card_mem hn, mul_sum]

theorem sum_total_sq {n : ℕ} (hn : 2 ≤ n) (x : ι → ℝ) :
    ∑ s ∈ samples ι n, total x s ^ 2 =
      (Fintype.card ι - 1).choose (n - 1) * ∑ i, x i ^ 2 +
        (Fintype.card ι - 2).choose (n - 2) * ((∑ i, x i) ^ 2 - ∑ i, x i ^ 2) := by
  classical
  have hsq : ∀ s : Finset ι, total x s ^ 2 =
      ∑ i, ∑ j, if i ∈ s ∧ j ∈ s then x i * x j else 0 := by
    intro s
    rw [total, sq, sum_mul_sum, sum_mem_eq]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mem_eq]
    split_ifs with hi
    · exact sum_congr rfl fun j _ => by simp [hi]
    · simp [hi]
  simp only [hsq]
  rw [sum_comm]
  have hswap : ∀ i, ∑ s ∈ samples ι n, ∑ j, (if i ∈ s ∧ j ∈ s then x i * x j else 0) =
      ∑ j, (#((samples ι n).filter fun s => i ∈ s ∧ j ∈ s) : ℝ) * (x i * x j) := by
    intro i
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp only [hswap]
  have hdiag : ∀ i, ∑ j, (#((samples ι n).filter fun s => i ∈ s ∧ j ∈ s) : ℝ) * (x i * x j) =
      (Fintype.card ι - 1).choose (n - 1) * x i ^ 2 +
        (Fintype.card ι - 2).choose (n - 2) * (x i * ∑ j, x j - x i ^ 2) := by
    intro i
    have hs : ∑ j, x j = x i + ∑ j ∈ univ.erase i, x j := (add_sum_erase _ _ (mem_univ i)).symm
    have hrest : ∑ j ∈ univ.erase i,
        (#((samples ι n).filter fun s => i ∈ s ∧ j ∈ s) : ℝ) * (x i * x j) =
        (Fintype.card ι - 2).choose (n - 2) * (x i * ∑ j ∈ univ.erase i, x j) := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun j hj => by rw [card_mem_pair hn (Ne.symm (ne_of_mem_erase hj))]
    rw [← add_sum_erase _ _ (mem_univ i), hrest, hs]
    simp only [and_self]
    rw [card_mem (by omega)]
    ring
  simp only [hdiag, sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_mul, sq]

theorem choose_one {N n : ℕ} (hn : 1 ≤ n) (h : n ≤ N) :
    (N : ℝ) * (N - 1).choose (n - 1) = n * N.choose n := by
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have := Nat.add_one_mul_choose_eq N n
  rw [mul_comm ((N + 1).choose (n + 1))] at this
  exact_mod_cast this

theorem choose_two {N n : ℕ} (hn : 2 ≤ n) (h : n ≤ N) :
    (N : ℝ) * (N - 1) * (N - 2).choose (n - 2) = n * (n - 1) * N.choose n := by
  obtain ⟨N, rfl⟩ : ∃ N', N = N' + 2 := ⟨N - 2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 := Nat.add_one_mul_choose_eq N n
  have h2 := Nat.add_one_mul_choose_eq (N + 1) (n + 1)
  have e1 : ((N + 1 : ℕ) : ℝ) * N.choose n = (N + 1).choose (n + 1) * (n + 1 : ℕ) := by
    exact_mod_cast h1
  have e2 : ((N + 1 + 1 : ℕ) : ℝ) * (N + 1).choose (n + 1) =
      (N + 1 + 1).choose (n + 1 + 1) * (n + 1 + 1 : ℕ) := by exact_mod_cast h2
  push_cast at e1 e2 ⊢
  linear_combination (↑N + 1 + 1) * e1 + (↑n + 1) * e2

/-- **Unbiasedness of the sample total.** -/
theorem mean {n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ Fintype.card ι) (x : ι → ℝ) :
    (∑ s ∈ samples ι n, total x s) / #(samples ι n) =
      n * ((∑ i, x i) / Fintype.card ι) := by
  classical
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  have hC : (0 : ℝ) < (Fintype.card ι).choose n := by exact_mod_cast Nat.choose_pos hnN
  have h1 := choose_one hn hnN
  rw [sum_total hn, samples, card_powersetCard, card_univ, div_eq_iff hC.ne']
  field_simp
  linear_combination (∑ i, x i) * h1

/-- **Finite population correction.** -/
theorem var {n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ Fintype.card ι) (x : ι → ℝ) :
    (∑ s ∈ samples ι n, (total x s - n * ((∑ i, x i) / Fintype.card ι)) ^ 2) /
        #(samples ι n) =
      n * ((∑ i, x i ^ 2) / Fintype.card ι - ((∑ i, x i) / Fintype.card ι) ^ 2) *
        (Fintype.card ι - n) / (Fintype.card ι - 1) := by
  classical
  have hN2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn.trans hnN
  have hC : (0 : ℝ) < (Fintype.card ι).choose n := by exact_mod_cast Nat.choose_pos hnN
  have h1 := choose_one (by omega : 1 ≤ n) hnN
  have h2 := choose_two hn hnN
  have hN1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have hN0 : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have hC1 : ((Fintype.card ι - 1).choose (n - 1) : ℝ) =
      n * (Fintype.card ι).choose n / Fintype.card ι := by
    rw [eq_div_iff hN0]; linear_combination h1
  have hC2 : ((Fintype.card ι - 2).choose (n - 2) : ℝ) =
      n * (n - 1) * (Fintype.card ι).choose n / (Fintype.card ι * (Fintype.card ι - 1)) := by
    rw [eq_div_iff (mul_ne_zero hN0 hN1)]; linear_combination h2
  have e : ∀ s, (total x s - n * ((∑ i, x i) / Fintype.card ι)) ^ 2 = total x s ^ 2 -
      2 * (n * ((∑ i, x i) / Fintype.card ι)) * total x s +
        (n * ((∑ i, x i) / Fintype.card ι)) ^ 2 := fun s => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [sum_total_sq hn, sum_total (by omega), samples, card_powersetCard, card_univ, hC1, hC2]
  field_simp
  ring

end SRS
