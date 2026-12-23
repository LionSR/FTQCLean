/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The Horvitz–Thompson estimator

A sampling design on a finite population `ι` is a probability `p` on a finite family `D` of
samples `s ⊆ ι`. The first and second order inclusion probabilities are
`πᵢ = ∑_{s ∋ i} p s` and `πᵢⱼ = ∑_{s ∋ i, j} p s`. For values `y : ι → ℝ` the Horvitz–Thompson
estimator of the total `Y = ∑ yᵢ` is `Ŷ(s) = ∑_{i ∈ s} yᵢ / πᵢ`.

* `HT.mean` (**unbiasedness**): if every `πᵢ > 0`, then `𝔼 Ŷ = Y`.
* `HT.second`: `𝔼 Ŷ² = ∑ᵢ ∑ⱼ πᵢⱼ yᵢ yⱼ / (πᵢ πⱼ)`.
* `HT.var`: `Var Ŷ = ∑ᵢ ∑ⱼ (πᵢⱼ - πᵢ πⱼ) yᵢ yⱼ / (πᵢ πⱼ)`.
* `HT.sum_pi_pair`: for a design of fixed size `n`, `∑ⱼ πᵢⱼ = n πᵢ` and `∑ᵢ πᵢ = n`.
* `HT.var_syg` (**Sen–Yates–Grundy**): for a design of fixed size,
  `Var Ŷ = ½ ∑ᵢ ∑ⱼ (πᵢ πⱼ - πᵢⱼ) (yᵢ/πᵢ - yⱼ/πⱼ)²`; so `Ŷ` is exact when `yᵢ ∝ πᵢ`.

## References

* D. G. Horvitz, D. J. Thompson, *A generalization of sampling without replacement from a finite
  universe*, J. Amer. Stat. Assoc. 47 (1952), 663–685.
* A. R. Sen (1953); F. Yates, P. M. Grundy, J. R. Stat. Soc. B 15 (1953), 253–261.
-/

open Finset

namespace HT

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Finset (Finset ι)) (p : Finset ι → ℝ)

/-- First order inclusion probabilities. -/
def π (i : ι) : ℝ := ∑ s ∈ D, if i ∈ s then p s else 0

/-- Second order inclusion probabilities. -/
def π2 (i j : ι) : ℝ := ∑ s ∈ D, if i ∈ s ∧ j ∈ s then p s else 0

/-- The Horvitz–Thompson estimator. -/
noncomputable def est (y : ι → ℝ) (s : Finset ι) : ℝ := ∑ i ∈ s, y i / π D p i

theorem sum_mem_eq (s : Finset ι) (g : ι → ℝ) :
    ∑ i ∈ s, g i = ∑ i, if i ∈ s then g i else 0 := by
  rw [sum_ite_mem, univ_inter]

omit [Fintype ι] in
theorem π2_self (i : ι) : π2 D p i i = π D p i := by simp [π2, π]

omit [Fintype ι] in
theorem π2_comm (i j : ι) : π2 D p i j = π2 D p j i := by
  simp only [π2, and_comm]

/-- **Unbiasedness.** -/
theorem mean (y : ι → ℝ) (hπ : ∀ i, π D p i ≠ 0) :
    ∑ s ∈ D, p s * est D p y s = ∑ i, y i := by
  simp only [est, sum_mem_eq _ (fun i => y i / π D p i), mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have : ∑ s ∈ D, p s * (if i ∈ s then y i / π D p i else 0) = y i / π D p i * π D p i := by
    rw [π, mul_sum]
    exact sum_congr rfl fun s _ => by split_ifs <;> ring
  rw [this, div_mul_cancel₀ _ (hπ i)]

/-- The second moment. -/
theorem second (y : ι → ℝ) :
    ∑ s ∈ D, p s * est D p y s ^ 2 =
      ∑ i, ∑ j, π2 D p i j * (y i / π D p i) * (y j / π D p j) := by
  have hsq : ∀ s : Finset ι, est D p y s ^ 2 =
      ∑ i, ∑ j, if i ∈ s ∧ j ∈ s then (y i / π D p i) * (y j / π D p j) else 0 := by
    intro s
    rw [est, sq, sum_mul_sum, sum_mem_eq]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mem_eq]
    split_ifs with hi
    · exact sum_congr rfl fun j _ => by simp [hi]
    · simp [hi]
  simp only [hsq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [π2, sum_mul, sum_mul]
  exact sum_congr rfl fun s _ => by split_ifs <;> ring

/-- **The variance of the Horvitz–Thompson estimator.** -/
theorem var (y : ι → ℝ) (hπ : ∀ i, π D p i ≠ 0) (hp : ∑ s ∈ D, p s = 1) :
    ∑ s ∈ D, p s * (est D p y s - ∑ i, y i) ^ 2 =
      ∑ i, ∑ j, (π2 D p i j - π D p i * π D p j) * (y i / π D p i) * (y j / π D p j) := by
  have e : ∀ s, p s * (est D p y s - ∑ i, y i) ^ 2 = p s * est D p y s ^ 2 -
      2 * (∑ i, y i) * (p s * est D p y s) + (∑ i, y i) ^ 2 * p s := fun s => by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, second, mean D p y hπ, hp]
  have hY : (∑ i, y i) ^ 2 = ∑ i, ∑ j, π D p i * π D p j * (y i / π D p i) * (y j / π D p j) := by
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    field_simp [hπ i, hπ j]
  simp only [sub_mul, sum_sub_distrib]
  linear_combination (-1 : ℝ) * hY

/-- For a design of fixed size `n`: `∑ⱼ πᵢⱼ = n πᵢ`. -/
theorem sum_π2 {n : ℕ} (hD : ∀ s ∈ D, #s = n) (i : ι) : ∑ j, π2 D p i j = n * π D p i := by
  simp only [π2, π]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  by_cases hi : i ∈ s
  · simp only [hi, true_and, ↓reduceIte]
    rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, hD s hs, nsmul_eq_mul]
  · simp [hi]

/-- For a design of fixed size `n`: `∑ᵢ πᵢ = n`. -/
theorem sum_π {n : ℕ} (hD : ∀ s ∈ D, #s = n) (hp : ∑ s ∈ D, p s = 1) :
    ∑ i, π D p i = n := by
  simp only [π]
  rw [sum_comm]
  have : ∀ s ∈ D, ∑ i, (if i ∈ s then p s else 0) = n * p s := by
    intro s hs
    rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, hD s hs, nsmul_eq_mul]
  rw [sum_congr rfl this, ← mul_sum, hp, mul_one]

/-- **Sen–Yates–Grundy.** -/
theorem var_syg {n : ℕ} (hD : ∀ s ∈ D, #s = n) (y : ι → ℝ) (hπ : ∀ i, π D p i ≠ 0)
    (hp : ∑ s ∈ D, p s = 1) :
    ∑ s ∈ D, p s * (est D p y s - ∑ i, y i) ^ 2 =
      (∑ i, ∑ j, (π D p i * π D p j - π2 D p i j) *
        (y i / π D p i - y j / π D p j) ^ 2) / 2 := by
  rw [var D p y hπ hp]
  set a := fun i => y i / π D p i
  have e : ∀ i j, (π D p i * π D p j - π2 D p i j) * (y i / π D p i - y j / π D p j) ^ 2 =
      (π D p i * π D p j - π2 D p i j) * a i ^ 2 + (π D p j * π D p i - π2 D p j i) * a j ^ 2 -
        2 * ((π D p i * π D p j - π2 D p i j) * a i * a j) := by
    intro i j; rw [π2_comm D p j i]; simp only [a]; ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have h0 : ∀ i, ∑ j, (π D p i * π D p j - π2 D p i j) * a i ^ 2 = 0 := by
    intro i
    rw [← sum_mul, sum_sub_distrib, ← mul_sum, sum_π D p hD hp, sum_π2 D p hD]
    ring
  have h0' : ∑ i, ∑ j, (π D p j * π D p i - π2 D p j i) * a j ^ 2 = 0 := by
    rw [sum_comm]; exact sum_eq_zero fun i _ => h0 i
  rw [sum_eq_zero fun i _ => h0 i, h0']
  have : ∀ i j, (π D p i * π D p j - π2 D p i j) * a i * a j =
      -((π2 D p i j - π D p i * π D p j) * (y i / π D p i) * (y j / π D p j)) := by
    intro i j; simp only [a]; ring
  simp only [this, sum_neg_distrib]
  ring

end HT
