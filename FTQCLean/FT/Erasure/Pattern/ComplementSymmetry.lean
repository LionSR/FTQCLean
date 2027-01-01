/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Coupled
import FTQCLean.FT.Erasure.Pattern.Parallel

/-!
# Detecting broken complement symmetry with support tests

The observed pattern law is symmetric exactly when every subset has
equal probabilities of complete loss and complete survival. If all
one-site tests tie, then all two-site tests tie as well. A smallest
distinguishing subset therefore has at least three sites.

The weights need neither a product structure nor distinct flags.
-/

open Finset

namespace PatternLoss

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
  (X : Ω → Finset ι) (u : Ω → ℝ)

/-- Difference between the probabilities of complete loss and complete
survival of a support. -/
noncomputable def supportGap (T : Finset ι) : ℝ :=
  (∑ a with T ⊆ X a, u a) - ∑ a with T ⊆ (X a)ᶜ, u a

/-- The observed loss pattern has the same law as its complement. -/
def ComplementSymmetric : Prop :=
  ∀ E, fiberWeight X u E = fiberWeight X u Eᶜ

@[simp] theorem supportGap_compl (T : Finset ι) :
    supportGap (fun a => (X a)ᶜ) u T = -supportGap X u T := by
  simp [supportGap]

@[simp] theorem fiberWeight_compl (E : Finset ι) :
    fiberWeight (fun a => (X a)ᶜ) u E = fiberWeight X u Eᶜ := by
  have he (A : Finset ι) : Aᶜ = E ↔ A = Eᶜ := by
    constructor <;> intro h <;> simpa using congrArg (fun B : Finset ι => Bᶜ) h
  simp only [fiberWeight, he]

theorem supportGap_eq (T : Finset ι) :
    supportGap X u T = ∑ E with T ⊆ E, (fiberWeight X u E - fiberWeight X u Eᶜ) := by
  have h (Y : Ω → Finset ι) :
      (∑ E with T ⊆ E, fiberWeight Y u E) = ∑ a with T ⊆ Y a, u a := by
    simpa only [sum_filter, mul_ite, mul_one, mul_zero] using
      sum_fiberWeight_mul Y u (fun E => if T ⊆ E then 1 else 0)
  rw [sum_sub_distrib, h, ← funext (fiberWeight_compl X u), h]
  rfl

theorem complementSymmetric_iff : ComplementSymmetric X u ↔ ∀ T, supportGap X u T = 0 := by
  constructor
  · intro h T
    rw [supportGap_eq]
    exact sum_eq_zero fun E _ => sub_eq_zero.mpr (h E)
  intro h
  by_contra h'
  unfold ComplementSymmetric at h'
  push Not at h'
  obtain ⟨E, hE⟩ := h'
  obtain ⟨T, hT, hm⟩ := exists_max_image
    (univ.filter fun A => fiberWeight X u A ≠ fiberWeight X u Aᶜ) Finset.card
    ⟨E, mem_filter.mpr ⟨mem_univ _, hE⟩⟩
  specialize h T
  rw [supportGap_eq, sum_eq_single_of_mem T (mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩)] at h
  · exact (mem_filter.mp hT).2 (sub_eq_zero.mp h)
  intro A hA hne
  apply sub_eq_zero.mpr
  by_contra ha
  exact hne (eq_of_subset_of_card_le (mem_filter.mp hA).2
    (hm A (mem_filter.mpr ⟨mem_univ _, ha⟩))).symm

variable {X u}

theorem ComplementSymmetric.mean (h : ComplementSymmetric X u) (f : Finset ι → ℝ) :
    ∑ a, u a * f (X a) = ∑ a, u a * f (X a)ᶜ := by
  rw [← sum_fiberWeight_mul X, ← sum_fiberWeight_mul (fun a => (X a)ᶜ)]
  exact sum_congr rfl fun E _ => by rw [fiberWeight_compl, ← h E]

theorem ComplementSymmetric.parallel (h : ComplementSymmetric X u)
    (κ : Type) [Fintype κ] [DecidableEq κ] :
    ComplementSymmetric (PatternLoss.parallel κ X) (DiscreteEntropy.iid (M := κ) u) := by
  rw [complementSymmetric_iff]
  intro T
  unfold supportGap
  simp_rw [parallel_compl]
  rw [parallel_mass, parallel_mass, sub_eq_zero]
  exact prod_congr rfl fun k _ => sub_eq_zero.mp ((complementSymmetric_iff X u).mp h _)

theorem complementSymmetric_compl :
    ComplementSymmetric (fun a => (X a)ᶜ) u ↔ ComplementSymmetric X u := by
  simp only [complementSymmetric_iff, supportGap_compl, neg_eq_zero]

variable (X u)

theorem supportGap_sum :
    ∑ i, supportGap X u {i} = ∑ a, u a * (((X a).card : ℝ) - (X a)ᶜ.card) := by
  have h (Y : Ω → Finset ι) :
      (∑ i, ∑ a with {i} ⊆ Y a, u a) = ∑ a, u a * ((Y a).card : ℝ) := by
    simp_rw [singleton_subset_iff, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp [mul_comm]
  simp only [supportGap, sum_sub_distrib, h, mul_sub]

theorem supportGap_pair (i j : ι) :
    2 * supportGap X u {i, j} = supportGap X u {i} + supportGap X u {j} := by
  simp only [supportGap, sum_filter, insert_subset_iff, singleton_subset_iff, mem_compl,
    ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases hi : i ∈ X a <;> by_cases hj : j ∈ X a <;> simp [hi, hj] <;> ring

variable {X u}

/-- With no one-site bias, a failure of complement symmetry has an
inclusion-minimal witness with at least three elements. -/
theorem exists_min_supportGap (h : ¬ComplementSymmetric X u)
    (h₁ : ∀ i, supportGap X u {i} = 0) :
    ∃ T, 3 ≤ T.card ∧ supportGap X u T ≠ 0 ∧ ∀ A ⊂ T, supportGap X u A = 0 := by
  rw [complementSymmetric_iff] at h
  push Not at h
  obtain ⟨E, hE⟩ := h
  obtain ⟨T, hT, hm⟩ := exists_min_image
    (univ.filter fun A => supportGap X u A ≠ 0) Finset.card
    ⟨E, mem_filter.mpr ⟨mem_univ _, hE⟩⟩
  have hn := (mem_filter.mp hT).2
  refine ⟨T, ?_, hn, ?_⟩
  · by_contra! ht
    have he : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
    exfalso
    apply hn
    rcases he with he | he | he
    · simp [card_eq_zero.mp he, supportGap]
    · obtain ⟨i, rfl⟩ := card_eq_one.mp he
      exact h₁ i
    obtain ⟨i, j, _, rfl⟩ := card_eq_two.mp he
    linarith [supportGap_pair X u i j, h₁ i, h₁ j]
  intro A hA
  by_contra ha
  exact (card_lt_card hA).not_ge (hm A (mem_filter.mpr ⟨mem_univ _, ha⟩))

end PatternLoss
