/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ordering the basis vectors of a memory

Each positive weight gives a list of
multiples of its reciprocal. Sorting the lists together gives a permutation.
Zero weights are allowed and their whole list goes at the end. Ranks start at one.
-/

namespace Reliability.Storage

open Finset

variable {X : Type*} [Fintype X] {J : ℕ}

/-- An integer label with enough values to index a pattern and a counter. -/
abbrev Label (X : Type*) [Fintype X] (J : ℕ) := Fin (Fintype.card X * J)

/-- One-based value of a finite label. -/
def number {m : ℕ} (i : Fin m) : ℝ := (i.val : ℝ) + 1

theorem number_pos {m : ℕ} (i : Fin m) : 0 < number i := by
  unfold number
  positivity

/-- Sorting by the reciprocal avoids a convention for division by a zero weight. -/
noncomputable def score (w : X → ℝ) (x : X × Fin J) : ℝ := w x.1 / number x.2

/-- The bijection sending a rank to its pattern and counter. -/
noncomputable def order (w : X → ℝ) (J : ℕ) : Label X J ≃ X × Fin J :=
  let e : Label X J ≃ X × Fin J :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin])).symm
  (Tuple.sortDesc (score w ∘ e)).trans e

theorem antitone_order (w : X → ℝ) (J : ℕ) :
    Antitone (score w ∘ order w J) := by
  let e : Label X J ≃ X × Fin J :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin])).symm
  exact Tuple.antitone_sortDesc (score w ∘ e)

private theorem row_count (u : ℝ) (hu : 0 ≤ u) (J : ℕ) :
    (∑ j : Fin J, if number j ≤ u then 1 else 0) = min J ⌊u⌋₊ := by
  rw [← card_filter]
  by_cases h : ⌊u⌋₊ < J
  · have he : univ.filter (fun j : Fin J ↦ number j ≤ u) = Iio (⟨⌊u⌋₊, h⟩ : Fin J) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_Iio, Fin.lt_def]
      have hiff := Nat.le_floor_iff (n := j.val + 1) hu
      rw [Nat.cast_add, Nat.cast_one] at hiff
      exact hiff.symm
    rw [he, Fin.card_Iio, min_eq_right h.le]
  · have he : univ.filter (fun j : Fin J ↦ number j ≤ u) = univ := by
      refine eq_univ_of_forall fun j ↦ mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hh := (Nat.le_floor_iff hu).mp (show j.val + 1 ≤ ⌊u⌋₊ from
        le_trans j.isLt (le_of_not_gt h))
      simpa only [number, Nat.cast_add, Nat.cast_one] using hh
    rw [he, Finset.card_fin, min_eq_left (le_of_not_gt h)]

/-- The rank test for a positive threshold, including multiplicities. -/
theorem rank_iff {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) {t : ℝ} (ht : 0 < t)
    (i : Label X J) :
    number (order w J i).2 ≤ w (order w J i).1 * t ↔
      i.val < ∑ x, min J ⌊w x * t⌋₊ := by
  have hh (p : X × Fin J) : 1 / t ≤ score w p ↔ number p.2 ≤ w p.1 * t := by
    rw [score, div_le_div_iff₀ ht (number_pos _), one_mul]
  have hc : #{i : Label X J | 1 / t ≤ (score w ∘ order w J) i} =
      ∑ x, min J ⌊w x * t⌋₊ := by
    rw [card_filter]
    refine ((order w J).sum_comp (fun p ↦ if 1 / t ≤ score w p then 1 else 0)).trans ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ ?_
    simp_rw [hh]
    exact row_count _ (mul_nonneg (hw x) ht.le) J
  rw [← hc, Tuple.lt_card_ge_iff_apply_ge_of_antitone (antitone_order w J)]
  exact (hh _).symm


/-- For an input whose rank still leaves room for rounding, the counter is
bounded by the pattern weight times that rank plus the number of patterns. -/
theorem encode_le {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (i : Label X J) (hi : number i + Fintype.card X ≤ J) :
    number (order w J i).2 ≤ w (order w J i).1 * (number i + Fintype.card X) := by
  let t := number i + Fintype.card X
  have ht : 0 < t := add_pos_of_pos_of_nonneg (number_pos i) (Nat.cast_nonneg _)
  apply (rank_iff hw ht i).mpr
  have hrow (x : X) : w x * t ≤ ((min J ⌊w x * t⌋₊ : ℕ) : ℝ) + 1 := by
    have hu : w x ≤ 1 := (single_le_sum (f := w) (fun y _ ↦ hw y) (mem_univ x)).trans_eq h1
    rcases le_total J ⌊w x * t⌋₊ with h|h
    · rw [min_eq_left h]
      have hxt := mul_le_of_le_one_left ht.le hu
      exact hxt.trans (hi.trans (le_add_of_nonneg_right zero_le_one))
    · rw [min_eq_right h]
      exact (Nat.lt_floor_add_one _).le
  have hs := sum_le_sum (s := univ) (fun x _ ↦ hrow x)
  rw [← sum_mul, h1, one_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at hs
  have hnat : ((i.val + 1 : ℕ) : ℝ) ≤ ((∑ x, min J ⌊w x * t⌋₊ : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    exact le_of_add_le_add_right hs
  exact_mod_cast hnat

/-- The pattern receiving a low rank has strictly positive weight. -/
theorem encoded_pos {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (i : Label X J) (hi : number i + Fintype.card X ≤ J) :
    0 < w (order w J i).1 := by
  have hh := encode_le hw h1 i hi
  by_contra! h
  rw [le_antisymm h (hw _), zero_mul] at hh
  exact (number_pos _).not_ge hh

/-- Decoding costs at most the counter divided by the positive output weight.
The estimate also holds for ranks at which the encoding estimate is unavailable. -/
theorem decode_le {w : X → ℝ} (hw : ∀ x, 0 < w x) (h1 : ∑ x, w x = 1)
    (p : X × Fin J) :
    number ((order w J).symm p) ≤ number p.2 / w p.1 := by
  let t := number p.2 / w p.1
  have ht := div_pos (number_pos p.2) (hw p.1)
  have hc := (rank_iff (fun x ↦ (hw x).le) ht ((order w J).symm p)).mp
    (by rw [Equiv.apply_symm_apply, mul_div_cancel₀ _ (hw _).ne'])
  have hf (x : X) : ((min J ⌊w x * t⌋₊ : ℕ) : ℝ) ≤ w x * t :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg (hw x).le ht.le))
  have hs := sum_le_sum (s := univ) (fun x _ ↦ hf x)
  rw [← sum_mul, h1, one_mul] at hs
  have hcast := Nat.cast_le (α := ℝ) |>.mpr
    (Nat.succ_le_iff.mpr hc)
  simp only [Nat.cast_succ, Nat.cast_sum] at hcast
  exact hcast.trans hs

end Reliability.Storage
