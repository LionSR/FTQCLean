/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.LocalStochastic

/-!
# Product moments from joint containment

A multiplicative score on a random set admits the independent-noise
bound whenever every joint inclusion probability does. Only the
containment inequalities are used. The sample need not be a set.
-/

open Finset

variable {ι Ω : Type*} [DecidableEq ι] [Fintype Ω] {p : ι → ℝ}

/-- Expand a product over a random set in joint containment probabilities. -/
theorem Finset.prod_moment_eq (w : Ω → ℝ) (X : Ω → Finset ι) (S : Finset ι) (u : ι → ℝ) :
    ∑ y, w y * ∏ i ∈ S, (1 + if i ∈ X y then u i else 0) =
      ∑ U ∈ S.powerset, (∑ y with U ⊆ X y, w y) * ∏ i ∈ U, u i := by
  have term (F U : Finset ι) : (∏ i ∈ U, if i ∈ F then u i else 0) =
      if U ⊆ F then ∏ i ∈ U, u i else 0 := by
    rw [prod_ite_zero]
    exact if_congr Iff.rfl rfl rfl
  simp_rw [prod_one_add, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U _ => ?_
  simp_rw [term, mul_ite, mul_zero]
  rw [← sum_filter, ← Finset.sum_mul]

/-- Product domination from joint containment inequalities. -/
theorem Finset.prod_moment_le_of_superset {w : Ω → ℝ} {X : Ω → Finset ι}
    (h : ∀ U : Finset ι, ∑ y with U ⊆ X y, w y ≤ ∏ i ∈ U, p i)
    (S : Finset ι) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
    ∑ y, w y * ∏ i ∈ S, (1 + if i ∈ X y then u i else 0) ≤ ∏ i ∈ S, (1 + p i * u i) := by
  rw [prod_moment_eq, prod_one_add]
  refine sum_le_sum fun U _ => ?_
  rw [prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (h U) (prod_nonneg fun i _ => hu i)

/-- The fault path itself as the random set. -/
theorem IsLocalStochastic.prod_moment_le [Fintype ι] {w : Finset ι → ℝ}
    (noise : IsLocalStochastic w p) (S : Finset ι) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
    ∑ F, w F * ∏ i ∈ S, (1 + if i ∈ F then u i else 0) ≤ ∏ i ∈ S, (1 + p i * u i) :=
  prod_moment_le_of_superset (X := id) noise.sum_superset_le S u hu
