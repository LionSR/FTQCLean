/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Analysis.ListPacking
import FTQCLean.FT.Counting.Peierls.BadFamily

/-!
# Packing bipartitions of forbidden regions

A split of a region costs one unit at a subset of each side,
including two units at the empty set. Dual variables are prices of
subsets, so the price of a side increases under inclusion.
-/

open Finset

namespace FinitePacking

variable {I κ : Type*} [DecidableEq κ] {C : I → Finset κ} {b z : Finset κ → ℝ}

/-- The column indexed by `A` counts rows whose masks include `A`. -/
noncomputable def maskCharge (C : I → Finset κ) (i : I) (A : Finset κ) : ℝ :=
  if A ⊆ C i then 1 else 0

theorem maskCharge_nonneg (C : I → Finset κ) (i : I) (A : Finset κ) :
    0 ≤ maskCharge C i A := by unfold maskCharge; split <;> norm_num

theorem maskCharge_budget (hc : ∃ i, C i = ∅) (hb : ∀ A, 0 ≤ b A) (he : b ∅ = 1) :
    Budget (maskCharge C) b := by
  obtain ⟨i, hi⟩ := hc
  exact ⟨maskCharge_nonneg _, hb, ∅, i, he, fun _ => by simp [maskCharge],
    fun A hA => by simp [maskCharge, hi, hA]⟩

theorem packs_maskCharge_iff [Fintype I] {w : I → ℝ} :
    Packs (maskCharge C) b w ↔
    (∀ i, 0 ≤ w i) ∧ ∀ A, ∑ i with A ⊆ C i, w i ≤ b A := by
  simp only [Packs, maskCharge, mul_ite, mul_one, mul_zero, sum_filter]


variable [Fintype κ]

/-- Cumulative price of a realized mask. -/
noncomputable def price (z : Finset κ → ℝ) (T : Finset κ) : ℝ :=
  ∑ A, z A * maskCharge id T A

theorem price_eq_sum (z : Finset κ → ℝ) (T : Finset κ) :
    price z T = ∑ A ∈ T.powerset, z A := by
  have h : univ.filter (· ⊆ T) = T.powerset := by ext; simp
  rw [← h]
  simp [price, maskCharge, sum_filter]

theorem price_mono (hz : ∀ A, 0 ≤ z A) : Monotone (price z) := by
  intro S T h
  rw [price_eq_sum, price_eq_sum]
  exact sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr h) fun A _ _ => hz A

/-- Pointwise control of the probability of seeing an expensive mask. -/
theorem sum_expensive_le [Fintype I] {w : I → ℝ} (hw : Packs (maskCharge C) b w)
    (hz : ∀ A, 0 ≤ z A) (t : ℝ) :
    t * ∑ i with t ≤ price z (C i), w i ≤ ∑ A, z A * b A := by
  calc
    _ ≤ ∑ i, w i * price z (C i) := by
      rw [Finset.mul_sum, sum_filter]
      refine sum_le_sum fun i _ => ?_
      split
      · rw [mul_comm]; exact mul_le_mul_of_nonneg_left ‹_› (hw.1 _)
      · exact mul_nonneg (hw.1 _) <|
          sum_nonneg fun A _ => mul_nonneg (hz A) (maskCharge_nonneg ..)
    _ = ∑ A, z A * ∑ i, w i * maskCharge C i A := by
      simp only [price, Finset.mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ _ := sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hw.2 A) (hz A)

end FinitePacking

open FinitePacking

namespace BadFamily

variable {κ : Type*} [DecidableEq κ] {F : BadFamily κ} {z b : Finset κ → ℝ}

/-- A forbidden region together with one side of its partition. -/
abbrev Split (F : BadFamily κ) := {e : Finset κ × Finset κ // e.1 ∈ F ∧ e.2 ⊆ e.1}

/-- A unit split pays the marginal constraints of both sides. -/
noncomputable def cutLoad (F : BadFamily κ) (L : F.Split) (A : Finset κ) : ℝ :=
  maskCharge id L.val.2 A + maskCharge id (L.val.1 \ L.val.2) A

variable [Fintype κ]

theorem exists_equal_cuts (F : BadFamily κ) (hb : ∀ A, 0 ≤ b A) :
    ∃ p z, Packs F.cutLoad b p ∧ Covers F.cutLoad z ∧ ∑ L, p L = ∑ A, z A * b A := by
  apply exists_equal (fun _ _ => add_nonneg (maskCharge_nonneg ..) (maskCharge_nonneg ..)) hb
  exact fun L => ⟨∅, by simp [maskCharge]⟩

theorem cutCover_iff : Covers F.cutLoad z ↔
    (∀ A, 0 ≤ z A) ∧ ∀ R ∈ F, ∀ T ⊆ R, 1 ≤ price z T + price z (R \ T) := by
  simp only [Covers, cutLoad, mul_add, sum_add_distrib, price]
  exact and_congr_right fun _ =>
    ⟨fun h R hr T ht => h ⟨(R, T), hr, ht⟩, fun h L => h _ L.property.1 _ L.property.2⟩

theorem price_add_of_union {S T : Finset κ} (hz : Covers F.cutLoad z)
    (h : ¬ F.Avoiding (S ∪ T)) : 1 ≤ price z S + price z T := by
  obtain ⟨R, hr, hu⟩ := (not_avoiding_iff ..).mp h
  have hs : R \ (R ∩ S) ⊆ T := by
    rw [sdiff_inter_self_left]
    intro i hi
    obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (hu hi)).resolve_left hn
  have hm := price_mono hz.1
  exact ((cutCover_iff.mp hz).2 R hr _ inter_subset_left).trans
    (add_le_add (hm inter_subset_right) (hm hs))

end BadFamily
