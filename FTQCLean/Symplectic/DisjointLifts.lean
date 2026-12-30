/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.LowWeight

/-!
# Disjoint families of low-weight coset representatives

Cut two pieces of lengths `e` and `f` out of a shortest representative
of weight at least `e + f`. *All* replacements of the first piece
within budget and coset are disjoint from *all* replacements of the
second. Otherwise the two replacements shorten the original word.
-/

open Finset

namespace Symp

variable {ι K : Type*} [Fintype ι] [Field K] [DecidableEq K] {e f : ℕ}
    {U : Submodule K (Symp ι K)} {v : Symp ι K}

theorem disjoint_of_weight_add_ge {x y : Symp ι K}
    (h : weight x + weight y ≤ weight (x + y)) : Disjoint (support x) (support y) := by
  classical
  rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
  have h₁ := card_le_card (support_add_subset x y)
  have h₂ := card_union_add_card_inter (support x) (support y)
  unfold weight at h
  omega

/-- Two complete families of representatives on disjoint supports.
The coset minimality hypothesis concerns only the total word. -/
theorem exists_disjoint_lifts (hw : e + f ≤ weight v)
    (h : ∀ w, v - w ∈ U → weight v ≤ weight w) :
    ∃ a b : Symp ι K, weight a ≤ e ∧ weight b ≤ f ∧
      ∀ x y, weight x ≤ e → weight y ≤ f → a - x ∈ U → b - y ∈ U →
        Disjoint (support x) (support y) := by
  obtain ⟨r, c, hr, hc, he⟩ := exists_add_of_weight_le_add
    (show weight v ≤ e + f + (weight v - (e + f)) by omega)
  obtain ⟨a, b, ha, hb, hab⟩ := exists_add_of_weight_le_add hr
  refine ⟨a, b, ha, hb, fun x y hx hy hx' hy' => disjoint_of_weight_add_ge ?_⟩
  have hs : v - (x + y + c) ∈ U := by
    rw [← he, ← hab, add_sub_add_right_eq_sub, add_sub_add_comm]
    exact U.add_mem hx' hy'
  have h₁ := h _ hs
  have h₂ := weight_add_le (x + y) c
  omega

end Symp
