/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Boltzmann

/-!
# Local thermal moments with dependent binary checks

Raising any set of weights up to one costs at most the corresponding
change of the unconstrained partition function. Thus the product
moment of the defects is bounded by that for independent bits with
the same single-site weights. Arbitrarily large tilts are excluded.
-/

open Finset

namespace F2.Boltzmann

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {v w u : κ → ℝ} {γ z : ℝ}

omit [DecidableEq κ] in
private theorem free_pos (hw : ∀ i, 0 ≤ w i) : 0 < ∏ i, (1 + w i) :=
  prod_pos fun i _ => add_pos_of_pos_of_nonneg one_pos (hw i)

/-- A comparison for arbitrary site-dependent upward tilts. -/
theorem moment_prod_le (D : AddSubgroup (κ → F2))
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 1 ≤ u i) (hv : ∀ i, u i * w i ≤ 1) :
    ∑ y, prob D w y * weight u y ≤ ∏ i, (1 + u i * w i) / (1 + w i) := by
  classical
  let v (i : κ) := u i * w i
  have hh (i) : w i ≤ v i := le_mul_of_one_le_left (hw i) (hu i)
  have he (y : κ → F2) : weight w y * weight u y = weight v y := by
    rw [weight, weight, weight, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : y i = 0 <;> simp [hi, v, mul_comm]
  rw [sum_prob_mul, prod_div_distrib]
  simp_rw [he]
  have h := shifted_partition_le D 0 hw hh hv
  simp only [zero_add] at h
  rw [div_le_div_iff₀ (free_pos (fun i => (hw i).trans (hh i))) (free_pos hw)] at h
  rw [div_le_div_iff₀ (partition_pos D hw) (free_pos hw), mul_comm _ (partition D w)]
  exact h

/-- **Independent-bit bound on the thermal moment of any region.**
For constant `w i = z`, the right side is exactly the moment of
independent bits with probability `z / (1 + z)` of a defect. -/
theorem moment_le (D : AddSubgroup (κ → F2)) (hw : ∀ i, 0 ≤ w i)
    (hz : 0 ≤ z) (hle : ∀ i, w i ≤ z) (hγ : 1 ≤ γ) (h : γ * z ≤ 1)
    (A : Finset κ) :
    ∑ y, prob D w y * γ ^ #{i ∈ A | y i ≠ 0} ≤ ((1 + γ * z) / (1 + z)) ^ #A := by
  let u (i : κ) := if i ∈ A then γ else 1
  have hu (i) : 1 ≤ u i := by unfold u; split <;> simp [hγ]
  have hv (i) : u i * w i ≤ 1 :=
    (mul_le_mul (show u i ≤ γ by unfold u; split <;> simp [hγ]) (hle i)
      (hw i) (zero_le_one.trans hγ)).trans h
  have he (y : κ → F2) : γ ^ #{i ∈ A | y i ≠ 0} = weight u y := by
    rw [← prod_const, prod_filter, weight]
    have hh : ∏ i, (if i ∈ A then (if y i ≠ 0 then γ else 1) else 1) =
        ∏ i ∈ A, if y i ≠ 0 then γ else 1 := by rw [prod_ite_mem, univ_inter]
    rw [← hh]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : y i = 0 <;> simp [hi, u]
  simp_rw [he]
  refine (moment_prod_le D hw hu hv).trans ?_
  have he' : ∏ i, (if i ∈ A then (1 + γ * z) / (1 + z) else 1) =
      ((1 + γ * z) / (1 + z)) ^ #A := by rw [prod_ite_mem, univ_inter, prod_const]
  rw [← he']
  refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
  · have := zero_le_one.trans (hu i)
    have := hw i
    positivity
  have h₀ := hw i
  by_cases hi : i ∈ A
  · simp only [u, ite_eq_left hi]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_nonneg (sub_nonneg.2 hγ) (sub_nonneg.2 (hle i))]
  · simp [hi, u, (by positivity : 1 + w i ≠ 0)]

end F2.Boltzmann
