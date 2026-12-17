/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Hutchinson's trace estimator

For a real square matrix `A` and a uniformly random sign vector `z ∈ {±1}ⁿ`, the quadratic form
`zᵀ A z` is an unbiased estimate of `tr A` (`Hutchinson.sum_quad`):
`∑_z zᵀ A z = 2ⁿ tr A`. For symmetric `A` its variance is
`2 ∑_{i ≠ j} A_{ij}² = 2 (‖A‖_F² - ∑ᵢ A_{ii}²)` (`Hutchinson.sum_sq_sub`), the smallest among
the usual i.i.d. probe distributions.

The proofs use sign flips: if some coordinate occurs exactly once in a monomial `z_i z_j z_k z_l`,
flipping it is an involution of `{±1}ⁿ` that negates the monomial, so its sum vanishes.

## References

* M. F. Hutchinson, *A stochastic estimator of the trace of the influence matrix for Laplacian
  smoothing splines*, Comm. Statist. Simulation Comput. 18 (1989).
* H. Avron and S. Toledo, *Randomized algorithms for estimating the trace of an implicit
  symmetric positive semi-definite matrix*, J. ACM 58 (2011).
-/

open Finset Matrix

namespace Hutchinson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sign `±1` of a bit. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> norm_num [sgn]

/-- Flip the `i`-th bit. -/
def flip (i : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun z := Function.update z i (!z i)
  invFun z := Function.update z i (!z i)
  left_inv z := by funext j; by_cases h : j = i <;> simp [Function.update, h]
  right_inv z := by funext j; by_cases h : j = i <;> simp [Function.update, h]

omit [Fintype ι] in
lemma flip_self (i : ι) (z : ι → Bool) : flip i z i = !z i := by simp [flip]

omit [Fintype ι] in
lemma flip_ne {i j : ι} (h : j ≠ i) (z : ι → Bool) : flip i z j = z j := by
  simp [flip, Function.update_of_ne h]

/-- A function negated by a flip sums to zero. -/
lemma sum_eq_zero_of_flip {f : (ι → Bool) → ℝ} (i : ι) (hf : ∀ z, f (flip i z) = -f z) :
    ∑ z, f z = 0 := by
  have h := Equiv.sum_comp (flip i) f
  simp only [hf, sum_neg_distrib] at h
  linarith

/-- `∑_z zᵢ zⱼ = 2ⁿ δᵢⱼ`. -/
lemma sum_two (i j : ι) :
    ∑ z : ι → Bool, sgn (z i) * sgn (z j) = if i = j then 2 ^ Fintype.card ι else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [sgn_mul_self, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, mul_one, ↓reduceIte]
    push_cast; ring
  · simp only [hij, ↓reduceIte]
    refine sum_eq_zero_of_flip i fun z => ?_
    rw [flip_self, flip_ne (Ne.symm hij), sgn_not]
    ring

/-- The quadratic form `zᵀ A z` with `z = (±1)`. -/
def Q (A : Matrix ι ι ℝ) (z : ι → Bool) : ℝ := ∑ i, ∑ j, A i j * (sgn (z i) * sgn (z j))

/-- **Hutchinson's estimator is unbiased:** `∑_z zᵀ A z = 2ⁿ tr A`. -/
theorem sum_quad (A : Matrix ι ι ℝ) : ∑ z, Q A z = 2 ^ Fintype.card ι * trace A := by
  unfold Q
  calc ∑ z : ι → Bool, ∑ i, ∑ j, A i j * (sgn (z i) * sgn (z j))
      = ∑ i, ∑ j, A i j * ∑ z : ι → Bool, sgn (z i) * sgn (z j) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
    _ = 2 ^ Fintype.card ι * trace A := by
        simp only [sum_two, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
        rw [trace, mul_sum]
        exact sum_congr rfl fun i _ => by rw [Matrix.diag_apply]; ring

/-- The off-diagonal part of `A`. -/
def off (A : Matrix ι ι ℝ) (i j : ι) : ℝ := if i = j then 0 else A i j

lemma Q_sub_trace (A : Matrix ι ι ℝ) (z : ι → Bool) :
    Q A z - trace A = ∑ i, ∑ j, off A i j * (sgn (z i) * sgn (z j)) := by
  have : ∀ i j, A i j * (sgn (z i) * sgn (z j)) =
      off A i j * (sgn (z i) * sgn (z j)) + if i = j then A i i else 0 := by
    intro i j
    unfold off
    by_cases h : i = j
    · subst h; simp [sgn_mul_self]
    · simp [h]
  simp only [Q, this, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte, trace,
    Matrix.diag_apply]
  ring

/-- The fourth moments of the signs: for `i ≠ j` and `k ≠ l`, `∑_z zᵢ zⱼ z_k z_l` is `2ⁿ`
times the number of ways to match `{i, j}` with `{k, l}`. -/
lemma sum_four {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) :
    ∑ z : ι → Bool, sgn (z i) * sgn (z j) * (sgn (z k) * sgn (z l)) =
      2 ^ Fintype.card ι * ((if i = k ∧ j = l then 1 else 0) + if i = l ∧ j = k then 1 else 0) := by
  have hcard : ∑ _z : ι → Bool, (1 : ℝ) = 2 ^ Fintype.card ι := by
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      mul_one]
    push_cast; ring
  by_cases h1 : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := h1
    have : ¬ (i = j ∧ j = i) := fun h => hij h.1
    simp only [and_self, ↓reduceIte, this, add_zero, mul_one]
    rw [← hcard]
    refine sum_congr rfl fun z _ => ?_
    have := sgn_mul_self (z i); have := sgn_mul_self (z j)
    nlinarith
  by_cases h2 : i = l ∧ j = k
  · obtain ⟨rfl, rfl⟩ := h2
    simp only [h1, ↓reduceIte, and_self, zero_add, mul_one]
    rw [← hcard]
    refine sum_congr rfl fun z _ => ?_
    have := sgn_mul_self (z i); have := sgn_mul_self (z j)
    nlinarith
  simp only [h1, h2, ↓reduceIte, add_zero, mul_zero]
  have hor : (i ≠ k ∧ i ≠ l) ∨ (j ≠ k ∧ j ≠ l) := by
    by_cases hik : i = k
    · subst hik
      exact Or.inr ⟨Ne.symm hij, fun h => h1 ⟨rfl, h⟩⟩
    · by_cases hil : i = l
      · subst hil
        exact Or.inr ⟨fun h => h2 ⟨rfl, h⟩, Ne.symm hij⟩
      · exact Or.inl ⟨hik, hil⟩
  rcases hor with ⟨hik, hil⟩ | ⟨hjk, hjl⟩
  · refine sum_eq_zero_of_flip i fun z => ?_
    rw [flip_self, flip_ne (Ne.symm hij), flip_ne (Ne.symm hik), flip_ne (Ne.symm hil), sgn_not]
    ring
  · refine sum_eq_zero_of_flip j fun z => ?_
    rw [flip_self, flip_ne hij, flip_ne (Ne.symm hjk), flip_ne (Ne.symm hjl), sgn_not]
    ring

lemma term_eq (A : Matrix ι ι ℝ) (i j k l : ι) :
    off A i j * off A k l *
        ∑ z : ι → Bool, sgn (z i) * sgn (z j) * (sgn (z k) * sgn (z l)) =
      2 ^ Fintype.card ι * (off A i j * off A k l *
        ((if i = k ∧ j = l then 1 else 0) + if i = l ∧ j = k then 1 else 0)) := by
  by_cases hij : i = j
  · simp [off, hij]
  by_cases hkl : k = l
  · simp [off, hkl]
  rw [sum_four hij hkl]
  ring

lemma inner_sum (A : Matrix ι ι ℝ) (i j : ι) :
    ∑ k, ∑ l, off A i j * off A k l *
        ((if i = k ∧ j = l then 1 else 0) + if i = l ∧ j = k then 1 else 0) =
      off A i j * (off A i j + off A j i) := by
  simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, ite_and]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]

/-- **Variance of Hutchinson's estimator.** For symmetric `A`,
`∑_z (zᵀ A z - tr A)² = 2ⁿ · 2 ∑_{i ≠ j} A_{ij}²`. -/
theorem sum_sq_sub {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    ∑ z, (Q A z - trace A) ^ 2 =
      2 ^ Fintype.card ι * (2 * ∑ i, ∑ j, if i = j then 0 else A i j ^ 2) := by
  have hz : ∀ z : ι → Bool, (Q A z - trace A) ^ 2 = ∑ i, ∑ j, ∑ k, ∑ l,
      off A i j * off A k l * (sgn (z i) * sgn (z j) * (sgn (z k) * sgn (z l))) := by
    intro z
    rw [Q_sub_trace, sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    ring
  rw [sum_congr rfl fun z _ => hz z]
  calc ∑ z : ι → Bool, ∑ i, ∑ j, ∑ k, ∑ l, off A i j * off A k l *
        (sgn (z i) * sgn (z j) * (sgn (z k) * sgn (z l)))
      = ∑ i, ∑ j, ∑ k, ∑ l, off A i j * off A k l *
        ∑ z : ι → Bool, sgn (z i) * sgn (z j) * (sgn (z k) * sgn (z l)) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [mul_sum]
    _ = 2 ^ Fintype.card ι * ∑ i, ∑ j, off A i j * (off A i j + off A j i) := by
        simp only [term_eq, ← mul_sum, inner_sum]
    _ = 2 ^ Fintype.card ι * (2 * ∑ i, ∑ j, if i = j then 0 else A i j ^ 2) := by
        congr 1
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        have : off A j i = off A i j := by
          unfold off
          by_cases h : i = j
          · simp [h]
          · simp only [Ne.symm h, h, ↓reduceIte]; exact hA.apply i j
        rw [this]
        unfold off
        split_ifs <;> ring

/-- **Chebyshev bound for Hutchinson's estimator.** The fraction of sign vectors with
`|zᵀ A z - tr A| ≥ t` is at most `2 ∑_{i ≠ j} A_{ij}² / t²`. -/
theorem card_dev_le {A : Matrix ι ι ℝ} (hA : A.IsSymm) {t : ℝ} (ht : 0 < t) :
    (#(univ.filter fun z => t ≤ |Q A z - trace A|) : ℝ) ≤
      2 ^ Fintype.card ι * (2 * ∑ i, ∑ j, if i = j then 0 else A i j ^ 2) / t ^ 2 := by
  rw [le_div_iff₀ (by positivity), ← sum_sq_sub hA, card_eq_sum_ones, Nat.cast_sum,
    Nat.cast_one, sum_mul, one_mul]
  calc ∑ z ∈ univ.filter fun z => t ≤ |Q A z - trace A|, t ^ 2
      ≤ ∑ z ∈ univ.filter fun z => t ≤ |Q A z - trace A|, (Q A z - trace A) ^ 2 := by
        refine sum_le_sum fun z hz => ?_
        have := (mem_filter.mp hz).2
        rw [← sq_abs (Q A z - trace A)]
        exact pow_le_pow_left₀ ht.le this 2
    _ ≤ ∑ z, (Q A z - trace A) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z _ _ => sq_nonneg _

end Hutchinson
