/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Repetition.SplitExcess
import FTQCLean.Stabilizer.Hilbert.Repetition.CheckBudget

/-!
# Check budgets force high-degree sites or links

A column cap of `2+w` allows each high-degree site to contribute at
most `w` incidences above degree two. The opposite quantum sector bounds
this cap. In particular under check weight seven every classical row
has weight at most four, and a row of weight four in one factor lowers
the other factor's maximum column weight to three.
-/

open Finset Matrix CSSCode

namespace HGP.RepBasis

variable {m d t : ℕ} {H K : Matrix (Fin m) (Fin (m + 1)) F2}

theorem high_budget (h : RepBasis H) {w : ℕ} (hw : H.ColWeightLe (2 + w)) :
    2 * m ≤ 2 + 2 * (links H).card + w * (high H).card := by
  have he : ∑ j, hammingNorm (H.col j) ≤ 2 * (m + 1) + w * (high H).card := by
    have hh : 2 * (m + 1) = ∑ _j : Fin (m + 1), 2 := by simp [mul_comm]
    rw [hh, high, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have hj := hw j
    split <;> simp <;> omega
  have hh := h.check_mass
  omega

theorem high_other (h : RepBasis H) (k : RepBasis K) (hm : 0 < m)
    (hx : (hgpHX H K).RowWeightLe 7) :
    2 * m ≤ 2 + 2 * (links K).card + 3 * (high K).card ∧
    ((links H).card = m ∨ 2 * m ≤ 2 + 2 * (links K).card + (high K).card) := by
  refine ⟨k.high_budget (w := 3) (h.col_of_check hm hx), ?_⟩
  rcases h.budget hx with he | he
  · exact .inl he
  · right
    simpa only [one_mul] using k.high_budget (w := 1) he

theorem four_of_seven (h : RepBasis H) (k : RepBasis K) (hm : 2 ≤ m)
    (hx : (hgpHX H K).RowWeightLe 7) : H.RowWeightLe 4 := by
  intro i
  have hp := h.row_even i
  by_contra! he
  have hc : K.ColWeightLe 1 := by
    intro j
    have hj := hx (i, j)
    rw [hammingNorm_row_hgpHX] at hj
    omega
  have hh := k.weight_deficit hc
  have hk := k.links_le
  omega

end HGP.RepBasis
