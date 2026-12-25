/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.LocalStochastic

/-!
# Marginals of independent noise

Under independent noise (`faultWeight`), the faults on a subset of the locations are again
independent with the same rates: an event that depends only on the locations in the image of an
embedding `f : β ↪ α` has the same probability as the pulled-back event under the independent noise
on `β` (`sum_faultWeight_comp`).
-/

open Finset

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem faultWeight_eq_prod (q : α → ℝ) (Φ : Finset α) :
    faultWeight q Φ = ∏ a, if a ∈ Φ then q a else 1 - q a := by
  rw [faultWeight, prod_ite, filter_mem_eq_inter, univ_inter]
  congr 2
  ext a
  simp

/-- The sum over all subsets of a product of factors that depend on membership. -/
theorem sum_prod_mem (h : α → Bool → ℝ) :
    ∑ Φ : Finset α, ∏ a, h a (decide (a ∈ Φ)) = ∏ a, (h a true + h a false) := by
  rw [prod_add (fun a => h a true) (fun a => h a false) univ, powerset_univ]
  refine sum_congr rfl fun t _ => ?_
  have : ∀ a, h a (decide (a ∈ t)) = if a ∈ t then h a true else h a false := fun a => by
    by_cases ha : a ∈ t <;> simp [ha]
  simp_rw [this]
  rw [prod_ite, filter_mem_eq_inter, univ_inter]
  congr 1
  refine prod_congr ?_ fun _ _ => rfl
  ext a
  simp

/-- **Marginal of independent noise.** -/
theorem sum_faultWeight_comp (f : β ↪ α) (q : α → ℝ) (g : Finset β → ℝ) :
    ∑ Φ : Finset α, faultWeight q Φ * g (univ.filter fun b => f b ∈ Φ) =
      ∑ Ψ : Finset β, faultWeight (q ∘ f) Ψ * g Ψ := by
  have hsplit : ∀ Φ : Finset α, faultWeight q Φ * g (univ.filter fun b => f b ∈ Φ) =
      ∑ Ψ : Finset β, faultWeight q Φ * (if (univ.filter fun b => f b ∈ Φ) = Ψ then 1 else 0) *
        g Ψ := fun Φ => by
    rw [sum_eq_single (univ.filter fun b => f b ∈ Φ) (fun Ψ _ hΨ => by simp [Ne.symm hΨ])
      (by simp)]
    simp
  simp_rw [hsplit]
  rw [sum_comm]
  refine sum_congr rfl fun Ψ _ => ?_
  rw [← sum_mul]
  congr 1
  set M := Ψ.map f
  set h : α → Bool → ℝ := fun a s => (if s then q a else 1 - q a) *
    (if a ∈ univ.map f then (if (s = true ↔ a ∈ M) then 1 else 0) else 1)
  have hΦ : ∀ Φ : Finset α, faultWeight q Φ *
      (if (univ.filter fun b => f b ∈ Φ) = Ψ then (1 : ℝ) else 0) = ∏ a, h a (decide (a ∈ Φ)) := by
    intro Φ
    rw [faultWeight_eq_prod]
    simp only [h, prod_mul_distrib]
    congr 1
    · refine prod_congr rfl fun a _ => ?_
      by_cases ha : a ∈ Φ <;> simp [ha]
    · rw [prod_ite_mem, univ_inter, prod_map]
      have key : (univ.filter fun b => f b ∈ Φ) = Ψ ↔ ∀ b, (f b ∈ Φ ↔ b ∈ Ψ) := by
        constructor
        · rintro rfl b; simp
        · intro hb; ext b; simp [hb b]
      by_cases hall : ∀ b, (f b ∈ Φ ↔ b ∈ Ψ)
      · simp only [key.2 hall, ↓reduceIte]
        refine (prod_eq_one fun b _ => ?_).symm
        have : f b ∈ M ↔ b ∈ Ψ := by simp [M]
        simp [hall b, this]
      · have hne : ¬ ((univ.filter fun b => f b ∈ Φ) = Ψ) := fun h' => hall (key.1 h')
        simp only [hne, ↓reduceIte]
        push Not at hall
        obtain ⟨b, hb⟩ := hall
        refine (prod_eq_zero (mem_univ b) ?_).symm
        have : f b ∈ M ↔ b ∈ Ψ := by simp [M]
        rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, this]
  simp_rw [hΦ]
  rw [sum_prod_mem, faultWeight_eq_prod]
  simp only [h]
  trans ∏ x, (if x ∈ univ.map f then (if x ∈ M then q x else 1 - q x) else 1)
  · refine prod_congr rfl fun x _ => ?_
    by_cases h1 : x ∈ univ.map f <;> by_cases h2 : x ∈ M <;> simp [h1, h2]
  · rw [prod_ite_mem, univ_inter, prod_map]
    refine prod_congr rfl fun b _ => ?_
    simp [M]
