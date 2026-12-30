/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi

/-!
# Boltzmann weights under binary linear constraints

Weight the nonzero bit at site `i` by `w i ∈ [0,1]`. Changing the
weights to `v i ≥ w i` with `v i * w i ≤ 1` and translating the subgroup
can only decrease its mass relative to the unconstrained product sum. This is a multivariate
binary character expansion, as in MacWilliams' identity (compare
`LinearCode.binaryMacWilliams` for the ordinary weight enumerator).
-/

noncomputable section

open Finset

namespace F2.Boltzmann

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {v w : κ → ℝ}

/-- A bit equal to one pays its site weight. -/
def weight (w : κ → ℝ) (y : κ → F2) : ℝ :=
  ∏ i, if y i = 0 then 1 else w i

omit [DecidableEq κ] in
theorem weight_mul (w v : κ → ℝ) (y : κ → F2) :
    weight (fun i => w i * v i) y = weight w y * weight v y := by
  rw [weight, weight, weight, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by split <;> simp

open Classical in
/-- Sum of weights restricted to a binary subgroup. -/
def partition (D : AddSubgroup (κ → F2)) (w : κ → ℝ) : ℝ := ∑ y : D, weight w y

omit [DecidableEq κ] in
theorem weight_nonneg (hw : ∀ i, 0 ≤ w i) (y : κ → F2) : 0 ≤ weight w y :=
  prod_nonneg fun i _ => by split <;> simp [hw i]

theorem partition_pos (D : AddSubgroup (κ → F2)) (hw : ∀ i, 0 ≤ w i) :
    0 < partition D w := by
  classical
  exact sum_pos' (fun _ _ => weight_nonneg hw _) ⟨0, mem_univ _, by simp [weight]⟩

open Classical in
/-- The probability of a binary word, zero outside the subgroup. -/
def prob (D : AddSubgroup (κ → F2)) (w : κ → ℝ) (y : κ → F2) : ℝ :=
  if y ∈ D then weight w y / partition D w else 0

theorem prob_nonneg (D : AddSubgroup (κ → F2)) (hw : ∀ i, 0 ≤ w i) (y : κ → F2) :
    0 ≤ prob D w y := by
  unfold prob
  split
  · exact div_nonneg (weight_nonneg hw _) (partition_pos D hw).le
  · exact le_rfl

open Classical in
theorem sum_prob_mul (D : AddSubgroup (κ → F2)) (w : κ → ℝ) (f : (κ → F2) → ℝ) :
    ∑ y, prob D w y * f y = (∑ y : D, weight w y * f y) / partition D w := by
  simp only [prob, ite_mul, zero_mul, div_mul_eq_mul_div, ← sum_filter, ← sum_div]
  exact congrArg (· / partition D w)
    (sum_subtype (p := fun y => y ∈ D) (univ.filter (· ∈ D))
      (fun y => by simp) (fun y => weight w y * f y))

theorem sum_prob (D : AddSubgroup (κ → F2)) (hw : ∀ i, 0 ≤ w i) :
    ∑ y, prob D w y = 1 := by
  have he := sum_prob_mul D w (fun _ => 1)
  simp only [mul_one] at he
  exact he.trans (div_self (partition_pos D hw).ne')

private def parity (A : Finset κ) : AddChar (κ → F2) ℝ where
  toFun y := ∏ i ∈ A, (-1 : ℝ) ^ (y i).val
  map_zero_eq_one' := by simp
  map_add_eq_mul' y z := by simp only [Pi.add_apply, F2.neg_one_pow_val_add, prod_mul_distrib]

omit [Fintype κ] [DecidableEq κ] in
private theorem abs_parity (A : Finset κ) (x : κ → F2) : |parity A x| = 1 := by
  have h := (parity A).map_add_eq_mul x x
  rw [F2.vec_add_self, AddChar.map_zero_eq_one] at h
  apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs, sq, ← h, one_pow]

open Classical in
private theorem sum_parity_nonneg (D : AddSubgroup (κ → F2)) (A : Finset κ) :
    0 ≤ ∑ y : D, parity A y := by
  change 0 ≤ ∑ y : D, ((parity A).compAddMonoidHom D.subtype) y
  rw [AddChar.sum_eq_ite]
  split <;> positivity

private def bias (z : ℝ) : ℝ := (1 - z) / (1 + z)

private theorem factor (a : F2) {z : ℝ} (hz : 0 ≤ z) :
    1 + bias z * (-1 : ℝ) ^ a.val = 2 * (if a = 0 then 1 else z) / (1 + z) := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    simp [bias, show (1 : F2).val = 1 by rfl] <;> field_simp <;> ring

open Classical in
private theorem expansion (D : AddSubgroup (κ → F2)) (x : κ → F2) (hw : ∀ i, 0 ≤ w i) :
    2 ^ Fintype.card κ *
        ((∑ y : D, weight w (x + y)) / ∏ i, (1 + w i)) =
      ∑ A : Finset κ, ((∏ i ∈ A, bias (w i)) * parity A x) * ∑ y : D, parity A y := by
  have he (y : κ → F2) : 2 ^ Fintype.card κ * weight w y / (∏ i, (1 + w i)) =
      ∑ A : Finset κ, (∏ i ∈ A, bias (w i)) * parity A y := by
    have hp : (∏ i, (1 + bias (w i) * (-1 : ℝ) ^ (y i).val)) =
        ∏ i, 2 * (if y i = 0 then 1 else w i) / (1 + w i) :=
      prod_congr rfl fun i _ => factor (y i) (hw i)
    rw [prod_div_distrib, prod_mul_distrib, prod_const, card_univ, prod_one_add,
      powerset_univ] at hp
    rw [← show _ = 2 ^ Fintype.card κ * weight w y / ∏ i, (1 + w i) from hp]
    exact sum_congr rfl fun A _ => prod_mul_distrib
  rw [← mul_div_assoc, mul_sum, sum_div]
  simp_rw [he, AddChar.map_add_eq_mul, ← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum ..).symm

open Classical in
/-- **Uniform partition comparison.** Translate the subgroup by any
word, allowing the weights to cross one up to the reciprocal of the
initial weight. The absolute Fourier biases can only decrease. -/
theorem shifted_partition_le (D : AddSubgroup (κ → F2)) (x : κ → F2)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i, w i ≤ v i) (hv : ∀ i, v i * w i ≤ 1) :
    (∑ y : D, weight v (x + y)) / (∏ i, (1 + v i)) ≤
      partition D w / (∏ i, (1 + w i)) := by
  have hv₀ (i) := (hw i).trans (h i)
  have hb (i) : |bias (v i)| ≤ bias (w i) := by
    have ha := hw i
    have hc := hv₀ i
    rw [abs_le, bias, bias, ← neg_div, div_le_div_iff₀ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    constructor <;> linarith [h i, hv i]
  apply le_of_mul_le_mul_left _ (show 0 < (2 : ℝ) ^ Fintype.card κ by positivity)
  have he := expansion D 0 hw
  simp only [zero_add, AddChar.map_zero_eq_one, mul_one] at he
  rw [expansion D x hv₀, partition, he]
  refine sum_le_sum fun A _ => mul_le_mul_of_nonneg_right ?_ (sum_parity_nonneg D A)
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_parity, mul_one, abs_prod]
  exact prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hb i

end F2.Boltzmann
