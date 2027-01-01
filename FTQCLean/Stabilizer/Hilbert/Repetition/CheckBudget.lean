/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Repetition.CheckWeights

/-!
# A check-weight budget forces links

Every product check weighs one row plus one column of the other
matrix. A row of weight at least four therefore constrains every
column in the opposite sector. With weight at most seven this forces
a linear number of weight-two rows. With weight at most five every
row in both factors must have weight two.
-/

open Finset Matrix CSSCode

namespace HGP.RepBasis

variable {m d t : ℕ} {H K : Matrix (Fin m) (Fin (m + 1)) F2}

theorem col_of_check (h : RepBasis H) {w : ℕ} (hm : 0 < m)
    (hx : (hgpHX H K).RowWeightLe w) : K.ColWeightLe (w - 2) := by
  intro j
  let i : Fin m := ⟨0, hm⟩
  have hi := h.two_or_four_le i
  have he := hx (i, j)
  rw [hammingNorm_row_hgpHX] at he
  omega

theorem budget (h : RepBasis H) {w : ℕ} (hw : (hgpHX H K).RowWeightLe w) :
    (links H).card = m ∨ K.ColWeightLe (w - 4) := by
  by_cases hh : ∀ i, hammingNorm (H.row i) = 2
  · left
    rw [h.card_links, filter_true_of_mem (fun i _ => hh i), card_univ, Fintype.card_fin]
  · push Not at hh
    obtain ⟨i, hi⟩ := hh
    have hr := (h.two_or_four_le i).resolve_left hi
    right
    intro j
    have hj := hw (i, j)
    rw [hammingNorm_row_hgpHX] at hj
    omega

theorem swapped_row_weight {w : ℕ} (hw : (hgpHZ H K).RowWeightLe w) :
    (hgpHX K H).RowWeightLe w := by
  rintro ⟨i, j⟩
  rw [hammingNorm_row_hgpHX, ← hammingNorm_row_hgpHZ]
  exact hw _

theorem five (h : RepBasis H) (k : RepBasis K) (hm : 2 ≤ m)
    (hw : (hgpHX H K).RowWeightLe 5) : (links H).card = m := by
  rcases h.budget hw with e | hu
  · exact e
  · have he := k.weight_deficit hu
    have hh := k.links_le
    omega

theorem six (h : RepBasis H) (k : RepBasis K) (hm : 2 ≤ m)
    (hx : (hgpHX H K).RowWeightLe 6) (hz : (hgpHZ H K).RowWeightLe 6) :
    m ≤ (links H).card + (links K).card := by
  rcases h.budget hx with e | hu
  · omega
  rcases k.budget (swapped_row_weight hz) with e | hv
  · omega
  have he := k.weight_deficit hu
  have hf := h.weight_deficit hv
  omega

theorem seven (h : RepBasis H) (k : RepBasis K) (hm : m + 1 = 2 * t - 1)
    (hx : (hgpHX H K).RowWeightLe 7) (hz : (hgpHZ H K).RowWeightLe 7) :
    m - 2 ≤ (links H).card + (links K).card := by
  rcases h.budget hx with e | hu
  · omega
  rcases k.budget (swapped_row_weight hz) with e | hv
  · omega
  have he := k.weight_deficit hu
  have hf := h.weight_deficit hv
  omega

end HGP.RepBasis
