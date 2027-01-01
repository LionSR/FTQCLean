/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Network.NetworkLaw

/-!
# Joint survival instead of product masks

Only upper bounds on probabilities of simultaneous survival are needed
to charge a product of pending wire budgets. This is the positive
monomial argument behind Chernoff bounds with negative dependence.
The individual bounds need not be attained. No assumption is made on
joint probabilities of specified breaks.
-/

open Finset KrausFamily

namespace AtomArray.Transport.PhaseNoise

variable {A : Type} [Fintype A] [DecidableEq A] {μ : (A → F2) → ℝ} {q : A → ℝ}

/-- Mass of masks leaving every site in `S` unmeasured. -/
noncomputable def intactMass (μ : (A → F2) → ℝ) (S : Finset A) : ℝ :=
  ∑ j, if ∀ i ∈ S, j i = 0 then μ j else 0

/-- The positive cylinder inequalities. Setting the cap to one on a
site makes survival there immaterial. -/
def JointSurvival (μ : (A → F2) → ℝ) (q : A → ℝ) : Prop :=
  ∀ S : Finset A, intactMass μ S ≤ ∏ i ∈ S, q i

private theorem expand_budgets (μ : (A → F2) → ℝ) (a b : A → ℝ) :
    ∑ j, μ j * ∏ i, (a i + if j i = 0 then b i else 0) =
      ∑ S ∈ (univ : Finset A).powerset, intactMass μ S * (∏ i ∈ S, b i) *
        ∏ i ∈ univ \ S, a i := by
  simp_rw [add_comm (a _), prod_add, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [intactMass, sum_mul, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : ∀ i ∈ S, j i = 0
  · rw [ite_eq_left h, prod_congr rfl (fun i hi => ite_eq_left (h i hi))]
    ring
  rw [ite_eq_right h]
  obtain ⟨i, hi, hi'⟩ := not_forall₂.mp h
  rw [prod_eq_zero hi (by rw [ite_eq_right hi']), zero_mul, mul_zero, zero_mul, zero_mul]

/-- **Criterion for products of affine budgets.** The expectation
of every such product is bounded by its independent counterpart. -/
theorem JointSurvival.product (h : JointSurvival μ q) {a b : A → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ j, μ j * ∏ i, (a i + if j i = 0 then b i else 0) ≤
      ∏ i, (a i + q i * b i) := by
  rw [expand_budgets]
  rw [show (∏ i, (a i + q i * b i)) = ∏ i, (q i * b i + a i) from
    prod_congr rfl fun _ _ => add_comm _ _, prod_add]
  refine sum_le_sum fun S _ => ?_
  rw [prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h S) (prod_nonneg fun i _ => hb i))
    (prod_nonneg fun i _ => ha i)

/-- For product masks each individual cylinder bound is sharp. -/
theorem intactMass_product (q : A → ℝ) (S : Finset A) :
    intactMass (phaseLaw (fun i => 1 - q i)) S = ∏ i ∈ S, q i := by
  let f (i : A) (x : F2) : ℝ := if i ∈ S → x = 0 then 1 else 0
  have h := visibility_prod q f
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun j _ => ?_
    simp [f, prod_boole]
  rw [← univ_inter S, ← filter_mem_eq_inter, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [hi, f]

end AtomArray.Transport.PhaseNoise
