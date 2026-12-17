/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# Prony's method: sparse exponential sums from `2s` samples

Let `f(t) = ∑_{j<s} cⱼ zⱼ^t` with nonzero coefficients `cⱼ` and distinct nodes `zⱼ` in a field.

* `hankel_eq` : the `s × s` Hankel matrix `H_{ab} = f(a + b)` factors as `Vᵀ diag(c) V` with
  `V` the Vandermonde matrix of the nodes, so `det H = ∏ cⱼ · (det V)² ≠ 0`.
* `prony_recurrence` : the coefficients of the Prony polynomial `P = ∏ⱼ (X - zⱼ)` annihilate
  `f`: `∑_{k ≤ s} P_k f(t + k) = 0` for all `t`.
* `prony_unique` : `P` is the only monic polynomial of degree `s` whose coefficients annihilate
  `f(t), …, f(t+s)` for `t < s`; it is computed from `f(0), …, f(2s-1)` by solving `H p = -b`.
* `nodes_eq_of_samples_eq` : two such sums with `s` terms that agree at `t = 0, …, 2s-1` have the
  same set of nodes.

This is the algebraic core of super-resolution, of the Berlekamp–Massey / Reed–Solomon syndrome
decoding (the error locator is a Prony polynomial) and of sparse polynomial interpolation.
-/

open Finset Matrix Polynomial

namespace Prony

variable {K : Type*} [Field K] {s : ℕ}

/-- The exponential sum `f(t) = ∑ⱼ cⱼ zⱼ^t`. -/
def f (c z : Fin s → K) (t : ℕ) : K := ∑ j, c j * z j ^ t

/-- The `s × s` Hankel matrix `H_{ab} = f(a + b)`. -/
def H (c z : Fin s → K) : Matrix (Fin s) (Fin s) K := Matrix.of fun a b => f c z ((a : ℕ) + b)

theorem hankel_eq (c z : Fin s → K) :
    H c z = (vandermonde z)ᵀ * diagonal c * vandermonde z := by
  ext a b
  simp only [H, f, of_apply, Matrix.mul_apply, transpose_apply, vandermonde_apply,
    diagonal_apply, mul_ite, mul_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_eq' univ j, ite_eq_left (mem_univ j), pow_add]
  ring

theorem det_H (c z : Fin s → K) : (H c z).det = (∏ j, c j) * (vandermonde z).det ^ 2 := by
  rw [hankel_eq, det_mul, det_mul, det_transpose, det_diagonal]; ring

theorem det_H_ne_zero {c z : Fin s → K} (hc : ∀ j, c j ≠ 0) (hz : Function.Injective z) :
    (H c z).det ≠ 0 := by
  rw [det_H]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => hc j)
    (pow_ne_zero _ (det_vandermonde_ne_zero_iff.mpr hz))

/-- The Prony polynomial `P = ∏ⱼ (X - zⱼ)`. -/
noncomputable def P (z : Fin s → K) : K[X] := ∏ j, (X - C (z j))

lemma P_eq (z : Fin s → K) : P z = ((univ.val.map z).map fun a => X - C a).prod := by
  rw [P, prod_eq_multiset_prod, Multiset.map_map]; rfl

lemma P_monic (z : Fin s → K) : (P z).Monic :=
  monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (z j)

lemma P_natDegree (z : Fin s → K) : (P z).natDegree = s := by
  rw [P_eq, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, card_val, card_univ,
    Fintype.card_fin]

lemma P_roots (z : Fin s → K) : (P z).roots = univ.val.map z := by
  rw [P_eq, roots_multiset_prod_X_sub_C]

/-- **The Prony recurrence**: `∑_{k ≤ s} P_k f(t+k) = 0`. -/
theorem prony_recurrence (c z : Fin s → K) (t : ℕ) :
    ∑ k ∈ range (s + 1), (P z).coeff k * f c z (t + k) = 0 := by
  simp only [f, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  have hev : (P z).eval (z j) = 0 := by
    simp [P, eval_prod, prod_eq_zero (mem_univ j)]
  rw [eval_eq_sum_range, P_natDegree] at hev
  have : ∑ k ∈ range (s + 1), (P z).coeff k * (c j * z j ^ (t + k)) =
      c j * z j ^ t * ∑ k ∈ range (s + 1), (P z).coeff k * z j ^ k := by
    rw [mul_sum]; refine sum_congr rfl fun k _ => ?_; rw [pow_add]; ring
  rw [this, hev, mul_zero]

/-- **Uniqueness of the Prony polynomial.** -/
theorem prony_unique {c z : Fin s → K} (hc : ∀ j, c j ≠ 0) (hz : Function.Injective z)
    {q : K[X]} (hq : q.Monic) (hqd : q.natDegree = s)
    (hrec : ∀ t < s, ∑ k ∈ range (s + 1), q.coeff k * f c z (t + k) = 0) : q = P z := by
  set d := q - P z with hd
  have hdeg : d.degree < s := by
    have := degree_sub_lt_left (p := q) (q := P z) (by
      rw [degree_eq_natDegree hq.ne_zero, degree_eq_natDegree (P_monic z).ne_zero, hqd,
        P_natDegree]) hq.ne_zero (by rw [hq.leadingCoeff, (P_monic z).leadingCoeff])
    rwa [degree_eq_natDegree hq.ne_zero, hqd] at this
  have hsum : ∀ t < s, ∑ k ∈ range s, d.coeff k * f c z (t + k) = 0 := by
    intro t ht
    have h1 := hrec t ht
    have h2 := prony_recurrence c z t
    have hqs : q.coeff s = 1 := by rw [← hqd]; exact hq.coeff_natDegree
    have hPs : (P z).coeff s = 1 := by
      have := (P_monic z).coeff_natDegree; rwa [P_natDegree] at this
    rw [sum_range_succ, hqs] at h1
    rw [sum_range_succ, hPs] at h2
    simp only [hd, coeff_sub, sub_mul, sum_sub_distrib]
    linear_combination h1 - h2
  have hmul : H c z *ᵥ (fun k : Fin s => d.coeff k) = 0 := by
    funext t
    simp only [mulVec, dotProduct, H, of_apply, Pi.zero_apply]
    rw [← hsum t t.isLt]
    rw [Fin.sum_univ_eq_sum_range (fun k => f c z ((t : ℕ) + k) * d.coeff k)]
    exact sum_congr rfl fun k _ => mul_comm _ _
  have hzero : (fun k : Fin s => d.coeff k) = 0 :=
    eq_zero_of_mulVec_eq_zero (det_H_ne_zero hc hz) hmul
  have hd0 : d = 0 := by
    ext k
    rcases Nat.lt_or_ge k s with hk | hk
    · simpa using congrFun hzero ⟨k, hk⟩
    · rw [coeff_zero]
      exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg (by exact_mod_cast hk))
  exact sub_eq_zero.mp hd0

/-- **Identifiability**: `2s` samples determine the nodes of an `s`-term exponential sum. -/
theorem nodes_eq_of_samples_eq {c z c' z' : Fin s → K} (hc : ∀ j, c j ≠ 0)
    (hz : Function.Injective z) (h : ∀ t < 2 * s, f c z t = f c' z' t) :
    univ.val.map z = univ.val.map z' := by
  have hrec : ∀ t < s, ∑ k ∈ range (s + 1), (P z').coeff k * f c z (t + k) = 0 := by
    intro t ht
    rw [← prony_recurrence c' z' t]
    refine sum_congr rfl fun k hk => ?_
    rw [h (t + k) (by have := mem_range.mp hk; omega)]
  have := prony_unique hc hz (P_monic z') (P_natDegree z') hrec
  rw [← P_roots, ← P_roots, this]

end Prony
