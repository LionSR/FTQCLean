/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Order.Filter.Basic

/-!
# Hoffman's ratio bound

Let `A` be a symmetric real matrix on a finite set `V` of `n` vertices with all row sums `d`
(e.g. the adjacency matrix of a `d`-regular graph), and let `λ ≤ 0` be a lower bound for its
Rayleigh quotient (e.g. its least eigenvalue): `λ ‖y‖² ≤ yᵀ A y` for all `y`. If `S` is
independent, i.e. `A i j = 0` for `i, j ∈ S`, then

  `|S| (d - λ) ≤ -λ n`, i.e. `α ≤ n (-λ) / (d - λ)`.

The proof evaluates the quadratic form at `y = n 1_S - |S| 1`, which is orthogonal to `1`.
Consequently the chromatic number is at least `1 - d / λ` (`HoffmanBound.chromatic`). As an
example, the complete graph has `α(Kₙ) ≤ 1` (`HoffmanBound.complete`).
-/

namespace HoffmanBound

open Finset

variable {V : Type*} [Fintype V]

/-- The quadratic form `yᵀ A y`. -/
def Q (A : V → V → ℝ) (y : V → ℝ) : ℝ := ∑ i, ∑ j, y i * A i j * y j

/-- **Hoffman's ratio bound.** -/
theorem hoffman (A : V → V → ℝ) (d lam : ℝ) (hsymm : ∀ i j, A i j = A j i)
    (hreg : ∀ i, ∑ j, A i j = d) (hmin : ∀ y : V → ℝ, lam * ∑ i, y i ^ 2 ≤ Q A y)
    (hlam : lam ≤ 0)
    (S : Finset V) (hS : ∀ i ∈ S, ∀ j ∈ S, A i j = 0) :
    (S.card : ℝ) * (d - lam) ≤ -lam * Fintype.card V := by
  classical
  set k : ℝ := (S.card : ℝ)
  set n : ℝ := (Fintype.card V : ℝ)
  set x : V → ℝ := fun i => if i ∈ S then 1 else 0
  have hx1 : ∑ i, x i = k := by simp [x, sum_ite_mem, k]
  have hx2 : ∑ i, x i ^ 2 = k := by
    rw [← hx1]; refine sum_congr rfl fun i _ => ?_; simp only [x]; split_ifs <;> norm_num
  have hQx : Q A x = 0 := by
    apply sum_eq_zero; intro i _
    apply sum_eq_zero; intro j _
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp [x, hi, hj, hS i hi j hj]
      · simp [x, hj]
    · simp [x, hi]
  have hrow : ∑ i, ∑ j, x i * A i j = d * k := by
    simp_rw [← mul_sum, hreg, ← sum_mul, hx1, mul_comm]
  have hcol : ∑ i, ∑ j, A i j * x j = d * k := by
    rw [sum_comm]
    simp_rw [← sum_mul, fun j => (by simp_rw [hsymm _ j]; exact hreg j :
      ∑ i, A i j = d), ← mul_sum, hx1]
  have hall : ∑ i, ∑ j, A i j = d * n := by simp [hreg, n, mul_comm]
  set y : V → ℝ := fun i => n * x i - k
  have hQy : Q A y = - (d * n * k ^ 2) := by
    have e : ∀ i j, y i * A i j * y j = n ^ 2 * (x i * A i j * x j) - n * k * (x i * A i j) -
        n * k * (A i j * x j) + k ^ 2 * A i j := fun i j => by simp only [y]; ring
    have h' : Q A y = n ^ 2 * Q A x - n * k * (∑ i, ∑ j, x i * A i j) -
        n * k * (∑ i, ∑ j, A i j * x j) + k ^ 2 * ∑ i, ∑ j, A i j := by
      simp only [Q, e, sum_add_distrib, sum_sub_distrib, mul_sum]
    rw [h', hQx, hrow, hcol, hall]
    ring
  have hy2 : ∑ i, y i ^ 2 = n * k * (n - k) := by
    have e : ∀ i, y i ^ 2 = n ^ 2 * x i ^ 2 - 2 * n * k * x i + k ^ 2 := fun i => by
      simp only [y]; ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      nsmul_eq_mul]
    rw [hx1, hx2]
    ring
  have h := hmin y
  rw [hQy, hy2] at h
  rcases (Nat.cast_nonneg S.card : (0 : ℝ) ≤ k).lt_or_eq with hk | hk
  · have hn : 0 < n := by
      have : S.card ≤ Fintype.card V := card_le_univ S
      simp only [n, Nat.cast_pos]
      have : 0 < S.card := by exact_mod_cast hk
      omega
    have : n * k * (lam * (n - k)) ≤ n * k * (-(d * k)) := by nlinarith
    have := le_of_mul_le_mul_left this (by positivity)
    nlinarith
  · rw [show k = 0 from hk.symm, zero_mul]
    have hn : 0 ≤ n := Nat.cast_nonneg _
    nlinarith

/-- The bound in ratio form. -/
theorem hoffman_ratio (A : V → V → ℝ) (d lam : ℝ) (hsymm : ∀ i j, A i j = A j i)
    (hreg : ∀ i, ∑ j, A i j = d) (hmin : ∀ y : V → ℝ, lam * ∑ i, y i ^ 2 ≤ Q A y)
    (hlam : lam ≤ 0)
    (hd : lam < d) (S : Finset V) (hS : ∀ i ∈ S, ∀ j ∈ S, A i j = 0) :
    (S.card : ℝ) ≤ -lam * Fintype.card V / (d - lam) := by
  rw [le_div_iff₀ (by linarith)]
  exact hoffman A d lam hsymm hreg hmin hlam S hS

/-- **Hoffman's chromatic bound**: a proper colouring with `c` colours (adjacent vertices, i.e.
`A i j ≠ 0`, get distinct colours) has `c (-λ) ≥ d - λ`, i.e. `χ ≥ 1 - d / λ`. -/
theorem chromatic [Nonempty V] (A : V → V → ℝ) (d lam : ℝ) (hsymm : ∀ i j, A i j = A j i)
    (hreg : ∀ i, ∑ j, A i j = d) (hmin : ∀ y : V → ℝ, lam * ∑ i, y i ^ 2 ≤ Q A y)
    (hlam : lam ≤ 0)
    {c : ℕ} (f : V → Fin c) (hf : ∀ i j, f i = f j → A i j = 0) :
    d - lam ≤ c * -lam := by
  classical
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hcls : ∀ a : Fin c, ((univ.filter fun i => f i = a).card : ℝ) * (d - lam) ≤
      -lam * Fintype.card V := fun a =>
    hoffman A d lam hsymm hreg hmin hlam _ fun i hi j hj => hf i j (by
      simp only [mem_filter] at hi hj; rw [hi.2, hj.2])
  have hsum : (Fintype.card V : ℝ) = ∑ a : Fin c, ((univ.filter fun i => f i = a).card : ℝ) := by
    rw [← Nat.cast_sum, ← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ)
      (fun _ _ => mem_univ _)]
  have h2 : (∑ a : Fin c, ((univ.filter fun i => f i = a).card : ℝ)) * (d - lam) ≤
      c * (-lam * Fintype.card V) := by
    rw [sum_mul]
    calc ∑ a : Fin c, ((univ.filter fun i => f i = a).card : ℝ) * (d - lam)
        ≤ ∑ _a : Fin c, -lam * Fintype.card V := sum_le_sum fun a _ => hcls a
      _ = c * (-lam * Fintype.card V) := by simp
  rw [← hsum] at h2
  have h3 : (Fintype.card V : ℝ) * (d - lam) ≤ Fintype.card V * (c * -lam) := by linarith
  exact le_of_mul_le_mul_left h3 hn

omit [Fintype V] in
/-- The complete graph: `A = J - I` has row sums `n - 1` and Rayleigh quotient `≥ -1`, so its
independent sets have at most one vertex. -/
theorem complete [Finite V] (S : Finset V) (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → False) :
    S.card ≤ 1 := by
  classical
  have := Fintype.ofFinite V
  have h := hoffman (fun i j => if i = j then 0 else 1) (Fintype.card V - 1) (-1)
    (fun i j => by simp only [eq_comm]) (fun i => by
      have e : ∀ j, (if i = j then (0 : ℝ) else 1) = 1 - if i = j then 1 else 0 := by
        intro j; split_ifs <;> norm_num
      rw [sum_congr rfl fun j _ => e j, sum_sub_distrib, sum_ite_eq]
      simp) (fun y => by
      have e : Q (fun i j => if i = j then (0 : ℝ) else 1) y = (∑ i, y i) ^ 2 - ∑ i, y i ^ 2 := by
        have e' : ∀ i j, y i * (if i = j then (0 : ℝ) else 1) * y j =
            y i * y j - if i = j then y i * y j else 0 := by
          intro i j; split_ifs <;> simp
        simp only [Q, e', sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sq, sum_mul_sum]
      rw [e]
      nlinarith [sq_nonneg (∑ i, y i)]) (by norm_num) S (fun i hi j hj => by
        split_ifs with h
        · rfl
        · exact (hS i hi j hj h).elim)
  have : (S.card : ℝ) * Fintype.card V ≤ Fintype.card V := by linarith
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp
  · have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
    have : (S.card : ℝ) ≤ 1 := by nlinarith
    exact_mod_cast this

end HoffmanBound
