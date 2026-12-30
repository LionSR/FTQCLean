/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

/-!
# Shared observations of a set of blocks

Each incidence from a block ends at a measured row. Count an incidence
as shared if at least one other incidence has the same end, even if both
originate at the same block. Suppose two histories can differ substantially
on a regular block only when at least half the incidences there are
shared. Assuming this restriction and 7/8 expansion
on the selected vertices, we count how many vertices must be exceptional,
then bound the amount of information to be specified on the set.

The statements are for finite multigraphs with any finite sets of labels.
No particular distribution or independence of the errors is used.
-/

open Finset

namespace Reliability.Incidences

variable {α β ι J : Type*} [DecidableEq β]

/-- Number of incidences at y. -/
def degree (s : Finset α) (f : α → β) (y : β) : ℕ := #{x ∈ s | f x = y}

/-- All incidences sharing an endpoint with another incidence. -/
def shared (s : Finset α) (f : α → β) : Finset α := {x ∈ s | 2 ≤ degree s f (f x)}

theorem shared_bound (s : Finset α) (f : α → β) :
    #(shared s f) + 2 * #(s.image f) ≤ 2 * #s := by
  have hw : (shared s f : Set α).MapsTo f (s.image f) :=
    fun _ hx ↦ mem_image_of_mem f (mem_filter.mp hx).1
  have hs : #s = ∑ y ∈ s.image f, degree s f y := card_eq_sum_card_image f s
  rw [card_eq_sum_card_fiberwise hw, hs, mul_sum,
    show 2 * #(s.image f) = ∑ _y ∈ s.image f, 2 by simp [Nat.mul_comm], ← sum_add_distrib]
  refine sum_le_sum fun y hy ↦ ?_
  have hpos : 0 < degree s f y := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  by_cases h : 2 ≤ degree s f y
  · have hsub : #{x ∈ shared s f | f x = y} ≤ degree s f y :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    omega
  · have hempty : {x ∈ shared s f | f x = y} = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ h ?_
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hx
      rw [← h₂]
      exact (mem_filter.mp h₁).2
    rw [hempty, card_empty]
    omega

/-- Count shared incidences separately at each initial vertex. -/
def load (s : Finset ι) (d : Finset J) (f : ι × J → β) (i : ι) : ℕ :=
  #{j ∈ d | 2 ≤ degree (s ×ˢ d) f (f (i, j))}

theorem load_bound (s : Finset ι) (d : Finset J) (f : ι × J → β) :
    (∑ i ∈ s, load s d f i) + 2 * #((s ×ˢ d).image f) ≤ 2 * (#s * #d) := by
  have he : #(shared (s ×ˢ d) f) = ∑ i ∈ s, load s d f i := by
    simp only [load, shared, card_filter, sum_product]
  rw [← he, ← card_product]
  exact shared_bound _ _

variable {s bad : Finset ι} {d : Finset J} {f : ι × J → β}

/-- If there are at least seven endpoints for every eight incidences,
at most half the vertices may have half of their own incidences shared. -/
theorem density (hd : 0 < #d) (hexp : 7 * (#s * #d) ≤ 8 * #((s ×ˢ d).image f))
    (hbad : bad ⊆ s) (h : ∀ i ∈ s, i ∉ bad → #d ≤ 2 * load s d f i) :
    #s ≤ 2 * #bad := by
  classical
  have h₁ : #(s \ bad) * #d ≤ 2 * ∑ i ∈ s, load s d f i := by
    calc
      _ = ∑ _i ∈ s \ bad, #d := by simp
      _ ≤ ∑ i ∈ s \ bad, 2 * load s d f i :=
        sum_le_sum fun i hi ↦ h i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
      _ ≤ ∑ i ∈ s, 2 * load s d f i :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ Nat.zero_le _
      _ = _ := (mul_sum _ _ _).symm
  have h₂ := load_bound s d f
  have h₃ : #(s \ bad) * #d + #bad * #d = #s * #d := by
    rw [← add_mul, card_sdiff_add_card_eq_card hbad]
  apply Nat.le_of_mul_le_mul_right _ hd
  rw [Nat.mul_assoc]
  omega

/-- Two arrays with costs z and z' on s. Every exceptional vertex pays a
full unit M between the arrays. The individual budgets bound the size of s
and the sum of any counts j which are bounded by M apart from the cost z'. -/
theorem two_costs {M c : ℝ} (z z' j : ι → ℝ)
    (hden : #s ≤ 2 * #bad) (hbad : bad ⊆ s) (hM : 0 ≤ M)
    (hpos : ∀ i ∈ s, 0 ≤ z i + z' i) (hpaid : ∀ i ∈ bad, M ≤ z i + z' i)
    (hz : ∑ i ∈ s, (z i - M / 8) ≤ c) (hz' : ∑ i ∈ s, (z' i - M / 8) ≤ c)
    (hj : ∀ i ∈ s, j i ≤ M + z' i) :
    M * #s ≤ 8 * c ∧ ∑ i ∈ s, j i ≤ 10 * c := by
  have h₁ : M * #s ≤ 2 * ∑ i ∈ s, (z i + z' i) := by
    have hc : (#s : ℝ) ≤ 2 * #bad := by exact_mod_cast hden
    have hh : ∑ _i ∈ bad, M ≤ ∑ i ∈ s, (z i + z' i) :=
      (sum_le_sum hpaid).trans (sum_le_sum_of_subset_of_nonneg hbad fun i hi _ ↦ hpos i hi)
    rw [sum_const, nsmul_eq_mul] at hh
    linarith only [mul_le_mul_of_nonneg_left hc hM, hh]
  have h₂ := sum_le_sum hj
  rw [sum_add_distrib] at h₁
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h₂
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hz hz'
  constructor <;> linarith only [h₁, h₂, hz, hz']

/-- Four vertices of degree two. Exactly one pair of incidences share
an endpoint. Both the expansion and the cardinality estimate are tight. -/
theorem four_vertices :
    ∃ (s bad : Finset (Fin 4)) (d : Finset (Fin 2)) (f : Fin 4 × Fin 2 → ℕ),
      0 < #d ∧ #s = 4 ∧ 7 * (#s * #d) = 8 * #((s ×ˢ d).image f) ∧ bad ⊆ s ∧
      (∀ i ∈ s, i ∉ bad → #d = 2 * load s d f i) ∧ #s = 2 * #bad := by
  refine ⟨univ, {2, 3}, univ, fun (i, j) ↦
    if i.val ≤ 1 ∧ j.val = 0 then 0 else 2 * i.val + j.val, ?_⟩
  decide

/-- Each array pays for one of the two exceptional vertices.
Both coefficients of the budget in the cost inequality are attained. -/
theorem sharp_costs :
    ∃ (s bad : Finset (Fin 4)) (z z' j : Fin 4 → ℝ),
      #s = 2 * #bad ∧ bad ⊆ s ∧
      (∀ i ∈ s, 0 ≤ z i + z' i) ∧ (∀ i ∈ bad, 8 ≤ z i + z' i) ∧
      ∑ i ∈ s, (z i - 8 / 8) = 4 ∧ ∑ i ∈ s, (z' i - 8 / 8) = 4 ∧
      (∀ i ∈ s, j i = 8 + z' i) ∧ (8 : ℝ) * #s = 8 * 4 ∧
      ∑ i ∈ s, j i = 10 * 4 := by
  refine ⟨{0, 1, 2, 3}, {2, 3}, fun i ↦ if i = 2 then 8 else 0,
    fun i ↦ if i = 3 then 8 else 0, fun i ↦ 8 + if i = 3 then 8 else 0, ?_⟩
  norm_num [Finset.insert_subset_iff, Finset.singleton_subset_iff]

end Reliability.Incidences
