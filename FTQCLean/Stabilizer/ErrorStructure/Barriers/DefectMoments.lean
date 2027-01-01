/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Boltzmann.Odds
import FTQCLean.Binary.Boltzmann.Tilt
import FTQCLean.FT.Noise.TailBounds.ProductMoment
import FTQCLean.Stabilizer.Expander.SmallSetFlip.LocalStochasticSet

/-!
# Local exponential moments of random defect sets

Local stochastic noise gives a moment bound for every tilt above
one. Linear constraints at thermal equilibrium give a sharper
bound for tilts up to the reciprocal of the squared weight.
-/

open Finset

variable {κ Ω : Type*} [DecidableEq κ] [Fintype Ω] {γ z ν : ℝ}

/-- A single multiplicative moment bound on every subset of sites. -/
def Finset.HasLocalMoment (p : Ω → ℝ) (F : Ω → Finset κ) (γ ν : ℝ) : Prop :=
  ∀ A : Finset κ, ∑ y, p y * γ ^ #(F y ∩ A) ≤ ν ^ #A

/-- Local stochasticity suffices, without any independence. -/
theorem SmallSetFlip.IsLocalStochasticSet.hasLocalMoment {p : Ω → ℝ} {F : Ω → Finset κ}
    (h : IsLocalStochasticSet p F z) (hγ : 1 ≤ γ) :
    HasLocalMoment p F γ (1 + z * (γ - 1)) := by
  intro A
  have hs (B : Finset κ) : ∑ y with B ⊆ F y, p y ≤ ∏ _i ∈ B, z := by
    rw [prod_const]
    exact h B
  have he := prod_moment_le_of_superset (X := F) hs A (fun _ => γ - 1)
    (fun _ => sub_nonneg.2 hγ)
  rw [prod_const] at he
  refine le_trans (le_of_eq (sum_congr rfl fun y _ => ?_)) he
  congr 1
  rw [inter_comm, ← prod_const, ← filter_mem_eq_inter, prod_filter]
  exact prod_congr rfl fun i _ => by split <;> simp

namespace F2.Boltzmann

variable [Fintype κ] {w : κ → ℝ}

/-- **Local stochasticity with arbitrary redundancies.** A joint
inclusion event sums over all completions of the specified bits. -/
theorem local_stochastic (D : AddSubgroup (κ → F2)) (hw : ∀ i, 0 ≤ w i)
    (hle : ∀ i, w i ≤ z) (hz : z ≤ 1) :
    SmallSetFlip.IsLocalStochasticSet (prob D w) F2.support z := by
  intro A
  have h := pattern_le D hw (fun i => (hle i).trans hz) A 1
  simp only [Pi.one_apply, one_ne_zero, ne_eq, not_false_eq_true, filter_true] at h
  have hp : ∑ y with ∀ i ∈ A, y i = 0, prob D w y ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => prob_nonneg D hw y).trans_eq
      (sum_prob D hw)
  have hc : ∏ i ∈ A, w i ≤ z ^ #A := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun i _ => hw i) fun i _ => hle i
  have eq (y : κ → F2) : A ⊆ F2.support y ↔ ∀ i ∈ A, y i = 1 := by
    simp only [Finset.subset_iff, F2.mem_support_iff_eq_one]
  simp_rw [eq]
  exact h.trans ((mul_le_of_le_one_right (prod_nonneg fun i _ => hw i) hp).trans hc)

/-- The tilted bound retains the independent-bit denominator. -/
theorem hasLocalMoment (D : AddSubgroup (κ → F2)) (hw : ∀ i, 0 ≤ w i)
    (hz : 0 ≤ z) (hle : ∀ i, w i ≤ z) (hγ : 1 ≤ γ) (h : γ * z ^ 2 ≤ 1) :
    HasLocalMoment (prob D w) F2.support γ ((1 + γ * z) / (1 + z)) := by
  intro A
  have he (y : κ → F2) : F2.support y ∩ A = A.filter fun i => y i ≠ 0 := by
    ext i
    simp [and_comm]
  simp_rw [he]
  exact moment_le D hw hz hle hγ h A

end F2.Boltzmann
