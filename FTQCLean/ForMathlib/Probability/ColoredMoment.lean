/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.GreedyColoring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Exponential moments from compatible colour classes

It suffices to control `2^(number of events)` on each compatible set
to control `2^⌊(total number of events)/D⌋` on all coordinates, where
`D` bounds the closed conflict degree. There is no factor `D` in front.
Only a finite nonnegative measure is needed.
-/

open Finset

namespace Finset

private theorem tangent_pow_two (k n : ℕ) :
    (1 + (n : ℝ) - k) * 2 ^ k ≤ 2 ^ n := by
  by_cases hn : n < k
  · have h : (n : ℝ) + 1 ≤ k := by exact_mod_cast hn
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (by positivity)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
  have hh : 1 + (m : ℝ) ≤ 2 ^ m := by
    exact_mod_cast (show 1 + m ≤ 2 ^ m by have := Nat.lt_two_pow_self (n := m); omega)
  rw [Nat.cast_add, pow_add, mul_comm (2 ^ k)]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem pow_two_card_div {ι : Type*} {D : ℕ} (c : ι → Fin D) (A : Finset ι) :
    (D : ℝ) * 2 ^ (A.card / D) ≤ ∑ i, (2 : ℝ) ^ #{j ∈ A | c j = i} := by
  let k := A.card / D
  have he : A.card = ∑ i, #{j ∈ A | c j = i} :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have hle : (D : ℝ) * k ≤ ∑ i, (#{j ∈ A | c j = i} : ℝ) := by
    exact_mod_cast (Nat.mul_div_le A.card D).trans_eq he
  refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => tangent_pow_two k
    #{j ∈ A | c j = i})
  rw [← sum_mul, sum_sub_distrib, sum_add_distrib, sum_const, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Integral exponential moment bound via a greedy proper colouring. -/
theorem sum_pow_two_card_div_le {ι Ω : Type*} [Finite ι] [DecidableEq ι] [Fintype Ω]
    {D : ℕ} (hd : 0 < D) (R : ι → ι → Prop)
    (hs : ∀ i j, R i j → R j i) (N : ι → Finset ι)
    (hi : ∀ i, i ∈ N i) (hn : ∀ i, (N i).card ≤ D) (hr : ∀ i j, j ∉ N i → R i j)
    (A : Ω → Finset ι) (μ : Ω → ℝ) (hμ : ∀ y, 0 ≤ μ y)
    {B : ℝ} (hb : ∀ S : Finset ι, (S : Set ι).Pairwise R →
      ∑ y, μ y * 2 ^ (A y ∩ S).card ≤ B) :
    ∑ y, μ y * 2 ^ ((A y).card / D) ≤ B := by
  classical
  let := Fintype.ofFinite ι
  obtain _ | m := D
  · omega
  have hD : 0 < (↑(m + 1) : ℝ) := by positivity
  have hdeg (i : ι) (_ : i ∈ univ) :
      #{j | j ≠ i ∧ ¬ R i j} ≤ m := by
    have hu : (univ.filter fun j => j ≠ i ∧ ¬ R i j) ⊆ (N i).erase i := by
      intro j hj
      obtain ⟨_, hj', hj''⟩ := mem_filter.mp hj
      exact mem_erase.mpr ⟨hj', by_contra fun h => hj'' (hr i j h)⟩
    refine (card_le_card hu).trans ?_
    rw [card_erase_of_mem (hi i)]
    have := hn i
    omega
  obtain ⟨c, hc⟩ := exists_coloring_of_card_filter_le univ (fun i j => ¬ R i j)
    (fun i j h => mt (hs j i) h) hdeg
  let S (i : Fin (m + 1)) := univ.filter fun j => c j = i
  have hS (i : Fin (m + 1)) : (S i : Set ι).Pairwise R := by
    intro j hj k hk hjk
    by_contra h
    exact hc j (mem_univ _) k (mem_univ _) hjk h
      ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm)
  refine (mul_le_mul_iff_right₀ hD).mp ?_
  rw [Finset.mul_sum]
  have he (y : Ω) (i : Fin (m + 1)) : A y ∩ S i = {j ∈ A y | c j = i} := by
    ext j
    simp [S]
  calc
    _ ≤ ∑ y, ∑ i, μ y * 2 ^ (A y ∩ S i).card := by
      refine sum_le_sum fun y _ => ?_
      simp only [he, ← Finset.mul_sum]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (pow_two_card_div c (A y)) (hμ y)
    _ ≤ ∑ _ : Fin (m + 1), B := by
      rw [sum_comm]
      exact sum_le_sum fun i _ => hb _ (hS i)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Finset
