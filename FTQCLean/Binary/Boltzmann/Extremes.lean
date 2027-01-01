/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Boltzmann.Repetition
import FTQCLean.Classical.Bounds.Singleton

/-!
# Exact extremizers of binary thermal moments

With the same odds at all sites, varying the tilt produces a sharp
transition. The full binary space and the repetition code realize
the two bounds, respectively, for all positive lengths.
-/

open Finset

namespace F2.Boltzmann

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem moment_identity (D : AddSubgroup (κ → F2)) (w u : κ → ℝ) :
    ∑ y, prob D w y * weight u y = partition D (fun i => u i * w i) / partition D w := by
  rw [sum_prob_mul, partition, partition]
  simp only [weight_mul, mul_comm]

private theorem partition_top (w : κ → ℝ) :
    partition ⊤ w = ∏ i, (1 + w i) := by
  classical
  rw [partition, ← sum_subtype (p := fun y => y ∈ (⊤ : AddSubgroup (κ → F2)))
    univ (fun _ => by simp) (weight w)]
  unfold weight
  rw [← Fintype.prod_sum (κ := fun _ => F2) (fun i a => if a = 0 then 1 else w i)]
  simp [F2.sum_eq]

/-- The full space attains the independent-bit bound. -/
theorem moment_top (w u : κ → ℝ) :
    ∑ y, prob ⊤ w y * weight u y = ∏ i, (1 + u i * w i) / (1 + w i) := by
  rw [moment_identity, partition_top, partition_top, prod_div_distrib]

private theorem partition_repetition [Nonempty κ] (w : κ → ℝ) :
    partition (LinearCode.repetitionCode F2 κ).toAddSubgroup w = 1 + ∏ i, w i := by
  classical
  let D := (LinearCode.repetitionCode F2 κ).toAddSubgroup
  let f (a : F2) : D := ⟨a • (1 : κ → F2), LinearCode.mem_repetitionCode.2 ⟨a, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      obtain ⟨i⟩ := ‹Nonempty κ›
      simpa [f] using congrArg (fun x : D => x.val i) hab
    · rintro ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := LinearCode.mem_repetitionCode.1 hx
      exact ⟨a, rfl⟩
  rw [partition, ← Fintype.sum_bijective f hf (fun a => weight w (f a)) _ (fun _ => rfl)]
  simp [F2.sum_eq, weight, f]

/-- One repeated bit attains the large-tilt bound. -/
theorem moment_repetition [Nonempty κ] (w u : κ → ℝ) :
    ∑ y, prob (LinearCode.repetitionCode F2 κ).toAddSubgroup w y * weight u y =
      (1 + ∏ i, u i * w i) / (1 + ∏ i, w i) := by
  rw [moment_identity, partition_repetition, partition_repetition]

/-- **Sharp transition for uniform tilt.** Optimize over every binary
linear constraint and every collection of site odds bounded by `z`.
No assertion about the optimizer's uniqueness is needed. -/
theorem isGreatest_moment (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {z γ : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (hγ : 1 ≤ γ) :
    IsGreatest {x : ℝ | ∃ (D : AddSubgroup (κ → F2)) (w : κ → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∀ i, w i ≤ z) ∧
      x = ∑ y, prob D w y * γ ^ #{i | y i ≠ 0}}
      (if γ * z ^ 2 ≤ 1 then ((1 + γ * z) / (1 + z)) ^ Fintype.card κ
        else (1 + (γ * z) ^ Fintype.card κ) / (1 + z ^ Fintype.card κ)) := by
  have he (y : κ → F2) : γ ^ #{i | y i ≠ 0} = weight (fun _ => γ) y := by
    rw [← prod_const, prod_filter, weight]
    exact prod_congr rfl fun i _ => by by_cases h : y i = 0 <;> simp [h]
  constructor
  · split
    · refine ⟨⊤, fun _ => z, fun _ => hz, fun _ => le_rfl, ?_⟩
      simp_rw [he, moment_top, prod_const, card_univ]
    · refine ⟨(LinearCode.repetitionCode F2 κ).toAddSubgroup, fun _ => z, fun _ => hz,
        fun _ => le_rfl, ?_⟩
      simp_rw [he, moment_repetition, prod_const, card_univ]
  · rintro _ ⟨D, w, hw, hle, rfl⟩
    split_ifs with h
    · simpa only [card_univ] using moment_le D hw hz hle hγ h univ
    · simp_rw [he]
      simpa only [prod_const, card_univ] using
        moment_prod_le_repetition D hw hle (fun _ => hz') (u := fun _ => γ)
          (fun _ => le_of_not_ge h)

end F2.Boltzmann
