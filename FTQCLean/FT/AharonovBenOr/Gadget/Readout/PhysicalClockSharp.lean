/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.PhysicalClock

/-!
# Sharpness of the repeated-address accounting

One physical wire is used at every virtual site. Even a Bernoulli
physical draw produces simultaneous marks everywhere, so any constant
virtual rate must have its full cardinality power at least the original
rate. The square-root loss for two overlapping windows is necessary.
-/

open Finset

namespace FTQCLean.AharonovBenOr.PhysicalClock

noncomputable section

def coin (η : ℝ) (h₀ : 0 ≤ η) (h₁ : η ≤ 1) : FaultRecordLaw Unit Unit where
  joint F _ := faultWeight (fun _ => η) F
  rates _ := η
  joint_nonneg F _ := faultWeight_nonneg (fun _ => h₀) (fun _ => h₁) F
  stochastic := by
    simpa only [Fintype.sum_unique] using
      isLocalStochastic_faultWeight (p := fun _ : Unit => η) (fun _ => h₀) (fun _ => h₁)

variable (B : Type) [Fintype B] [DecidableEq B]

def shared (_ : B) : Option Unit := some ()

omit [DecidableEq B] in
theorem shared_count : ReuseLE (shared B) (Fintype.card B) := by
  rintro ⟨⟩
  simp [shared]

omit [DecidableEq B] in
theorem shared_request [Nonempty B] (F : Finset Unit) :
    univ ⊆ pull (shared B) F ↔ ({()} : Finset Unit) ⊆ F := by
  obtain ⟨b⟩ := ‹Nonempty B›
  constructor
  · intro h
    obtain ⟨⟨⟩, ha, _⟩ := (mem_pull _ _ b).mp (h (mem_univ _))
    exact singleton_subset_iff.mpr ha
  · intro h i _
    exact (mem_pull _ _ i).mpr ⟨(), singleton_subset_iff.mp h, rfl⟩

theorem reuse_sharp [Nonempty B] {η q : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1)
    (h : IsLocalStochastic (fun S =>
      ∑ o, (coin η h₀ h₁).pushJoint (fun F _ => pull (shared B) F) S o) (fun _ => q)) :
    η ≤ q ^ Fintype.card B := by
  have hh := h.sum_superset_le univ
  rw [FaultRecordLaw.sum_superset_pushJoint, prod_const, card_univ] at hh
  refine le_trans (le_of_eq ?_) hh
  have he := sum_faultWeight_superset (fun _ : Unit => η) {()}
  rw [prod_singleton] at he
  refine he.symm.trans ?_
  simp only [FaultRecordLaw.jointEventMass, sum_filter, Fintype.sum_unique,
    shared_request, coin]

theorem two_flags {η : ℝ} (h₀ : 0 < η) (h₁ : η < 1) :
    ¬IsLocalStochastic (fun S => ∑ o, (coin η h₀.le h₁.le).pushJoint
      (fun F _ => pull (shared Bool) F) S o) (fun _ => η) := by
  intro h
  have he := reuse_sharp Bool h₀.le h₁.le h
  rw [Fintype.card_bool, sq] at he
  exact (not_lt.mpr he) (mul_lt_of_lt_one_right h₀ h₁)

end

end FTQCLean.AharonovBenOr.PhysicalClock
