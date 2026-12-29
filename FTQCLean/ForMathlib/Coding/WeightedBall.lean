/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Pi
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hamming balls with a budget at each coordinate

Given loads `p i ∈ [0,1]`, choose a cost `c i` per discrepancy with
`p i * c i ≤ 1`. The size of an open ball then depends on the sum of
the loads instead of the number of coordinates. Coordinates of load
zero can be excluded altogether.
-/

open Finset Real

variable {ι X : Type*} [Fintype ι] [DecidableEq X]

/-- Sum of the site costs at which two words differ. -/
noncomputable def weightedHammingDist (c : ι → ℝ) (x y : ι → X) : ℝ :=
  ∑ i, if x i = y i then 0 else c i

theorem weightedHammingDist_one (x y : ι → X) :
    weightedHammingDist (fun _ => 1) x y = (hammingDist x y : ℝ) := by
  rw [weightedHammingDist, hammingDist, ← sum_boole]
  exact sum_congr rfl fun i _ => by split <;> simp_all

namespace weightedHammingDist

variable {p : ι → ℝ} {g μ : ℝ}

private theorem exp_inv_le {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hμ : 1 ≤ μ) :
    exp (-μ * a⁻¹) ≤ exp (-μ) * a := by
  have h₁ : 1 ≤ a⁻¹ := (one_le_inv₀ ha).2 ha'
  have h₂ : a⁻¹ ≤ exp (μ * (a⁻¹ - 1)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [le_mul_of_one_le_left (sub_nonneg.2 h₁) hμ]
  apply (mul_inv_le_iff₀ ha).1
  refine (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

private theorem word_test {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (hμ : 1 ≤ μ)
    (ht : ∀ i, c i < g → exp (-μ * c i) ≤ exp (-μ) * p i)
    {x y : ι → X} (hd : weightedHammingDist c x y < g) :
    1 < exp (μ * g) * ∏ i, if x i = y i then 1 else exp (-μ) * p i := by
  have he : 1 < exp (μ * g) * exp (-μ * weightedHammingDist c x y) := by
    rw [← exp_add, Real.one_lt_exp_iff]
    linarith only [mul_lt_mul_of_pos_left hd (zero_lt_one.trans_le hμ)]
  refine he.trans_le (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  rw [weightedHammingDist, mul_sum, exp_sum]
  refine prod_le_prod₀ (fun i _ => (exp_pos _).le) fun i _ => ?_
  by_cases hi : x i = y i
  · simp [hi]
  have hc' : c i < g := by
    refine lt_of_le_of_lt ?_ hd
    have h := single_le_sum (f := fun j => if x j = y j then 0 else c j)
      (fun j _ => by split <;> [exact le_rfl; exact hc j]) (mem_univ i)
    simpa [weightedHammingDist, hi] using h
  simp only [ite_eq_right hi]
  exact ht i hc'

private theorem single_sum [Fintype X] (x : X) (r : ℝ) :
    ∑ a, (if x = a then 1 else r) ≤ exp ((Fintype.card X - 1 : ℝ) * r) := by
  have he (a : X) : (if x = a then 1 else r) = (if x = a then 1 - r else 0) + r := by
    split <;> ring
  simp_rw [he, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq,
    ite_eq_left (mem_univ _)]
  refine le_trans ?_ (Real.add_one_le_exp _)
  exact le_of_eq (by ring)

variable [DecidableEq ι]

omit [DecidableEq X] [DecidableEq ι] in
private theorem card_lt_product [Fintype X] {A : Finset (ι → X)} (ha : A.Nonempty)
    {r : ℝ} {W : ι → X → ℝ} (hw : ∀ i a, 0 ≤ W i a)
    (h₁ : ∀ y ∈ A, 1 < exp r * ∏ i, W i (y i))
    {u : ι → ℝ} (h₂ : ∀ i, ∑ a, W i a ≤ exp (u i)) :
    (A.card : ℝ) < exp (r + ∑ i, u i) := by
  classical
  have hs : ∑ y : ι → X, ∏ i, W i (y i) ≤ ∏ i, exp (u i) := by
    rw [← Fintype.prod_sum W]
    exact prod_le_prod₀ (fun i _ => sum_nonneg fun a _ => hw i a) fun i _ => h₂ i
  have ht : ∑ y ∈ A, exp r * ∏ i, W i (y i) ≤ ∑ y : ι → X, exp r * ∏ i, W i (y i) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ A) fun y _ _ =>
      mul_nonneg (exp_pos r).le (prod_nonneg fun i _ => hw i (y i))
  rw [exp_add, exp_sum]
  have hlt : (∑ _y ∈ A, (1 : ℝ)) < ∑ y ∈ A, exp r * ∏ i, W i (y i) :=
    sum_lt_sum_of_nonempty ha h₁
  rw [sum_const, nsmul_eq_mul, mul_one] at hlt
  refine hlt.trans_le (ht.trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hs (exp_pos r).le

/-- **Reciprocal loads.** At positive load charge its reciprocal.
This is the maximal cost allowed at each such site. For a binary
alphabet the exponent is `μ g + exp (-μ) ∑ i, p i`. -/
theorem exists_cost (X : Type*) [Fintype X] [DecidableEq X]
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1) (hg : 0 < g) (hμ : 1 ≤ μ) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, c i * p i ≤ 1) ∧
      ∀ x : ι → X, (#{y | weightedHammingDist c x y < g} : ℝ) <
        exp (μ * g + (Fintype.card X - 1 : ℝ) * exp (-μ) * ∑ i, p i) := by
  let c (i : ι) := if p i = 0 then g else (p i)⁻¹
  have hc (i) : 0 ≤ c i := by unfold c; split <;> [exact hg.le; exact inv_nonneg.2 (hp i)]
  refine ⟨c, hc, fun i => ?_, fun x => ?_⟩
  · unfold c
    split
    · rename_i h
      simp [h]
    · rename_i h
      rw [inv_mul_cancel₀ h]
  let W (i : ι) (a : X) := if x i = a then 1 else exp (-μ) * p i
  let A := univ.filter fun y => weightedHammingDist c x y < g
  have hx : x ∈ A := mem_filter.2 ⟨mem_univ _, by simpa [weightedHammingDist] using hg⟩
  have hw (i a) : 0 ≤ W i a := by
    unfold W
    split <;> [exact zero_le_one; exact mul_nonneg (exp_pos _).le (hp i)]
  have h₁ (y) (hy : y ∈ A) : 1 < exp (μ * g) * ∏ i, W i (y i) := by
    refine word_test (p := p) (x := x) (y := y) (g := g) hc hμ ?_ (mem_filter.1 hy).2
    intro i hi
    have hne : p i ≠ 0 := fun he => (by simp [c, he] at hi)
    simpa [c, hne] using exp_inv_le ((hp i).lt_of_ne hne.symm) (hp' i) hμ
  have h₂ (i) : ∑ a, W i a ≤ exp ((Fintype.card X - 1 : ℝ) * exp (-μ) * p i) := by
    rw [mul_assoc]
    exact single_sum (x i) (exp (-μ) * p i)
  rw [mul_sum]
  exact card_lt_product (A := A) ⟨x, hx⟩ hw h₁ h₂

end weightedHammingDist
