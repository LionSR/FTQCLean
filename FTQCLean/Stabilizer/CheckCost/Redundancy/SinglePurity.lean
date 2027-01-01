/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.SingleExact

/-!
# The sole purity exception for one-error correction

Yu et al., arXiv:0901.1968, Section III, note the degeneracy
exception at length six. Here we also determine the two possible
stabilizer weight distributions at that optimum, using integrality
of the first two shadow counts.
-/

open Finset

namespace StabCode

variable {ι : Type*} [Fintype ι] {S : StabCode ι} {n r : ℕ}

/-- The enumerator of any `[[6,1,≥3]]` stabilizer code is one of
two polynomials. In particular precisely one nonzero element has
weight below three. -/
theorem six_distribution (hn : Fintype.card ι = 6) (hr : S.rank = 5)
    (hd : S.DistGE 3) :
    S.shadowCount 0 = 0 ∧ S.shadowCount 1 = 2 ∧ S.weightCount 3 = 0 ∧
    ((S.weightCount 1 = 1 ∧ S.weightCount 2 = 0 ∧ S.weightCount 4 = 15 ∧
      S.weightCount 5 = 15 ∧ S.weightCount 6 = 0) ∨
     (S.weightCount 1 = 0 ∧ S.weightCount 2 = 1 ∧ S.weightCount 4 = 11 ∧
      S.weightCount 5 = 16 ∧ S.weightCount 6 = 3)) := by
  have ha := S.sum_weightCount
  have hb := S.macWilliams (R := ℤ) 1
  have hc := S.macWilliams (R := ℤ) 2
  have hs := S.shadow_macWilliams (R := ℤ) 0
  have ht := S.shadow_macWilliams (R := ℤ) 1
  rw [distGE_iff_dualWeightCount_eq.mp hd 1 (by decide) (by decide)] at hb
  rw [distGE_iff_dualWeightCount_eq.mp hd 2 (by decide) (by decide)] at hc
  norm_num [hn, hr, sum_range_succ, krawtchouk, Nat.choose] at ha hb hc hs ht
  have h₁ : S.weightCount 1 + S.weightCount 2 + S.weightCount 3 +
      4 * S.shadowCount 0 = 1 := by linarith only [ha, hb, hc, hs]
  have h₂ : S.weightCount 1 + S.weightCount 2 + 3 = 2 * S.shadowCount 1 := by
    linarith only [ha, hb, hc, hs, ht]
  have hx : S.shadowCount 0 = 0 ∧ S.shadowCount 1 = 2 ∧ S.weightCount 3 = 0 ∧
      S.weightCount 1 + S.weightCount 2 = 1 := by clear ha hb hc hs ht; omega
  refine ⟨hx.1, hx.2.1, hx.2.2.1, ?_⟩
  have hw := hx.2.2.2
  have hv := hx.2.2.1
  rcases (show S.weightCount 1 = 1 ∨ S.weightCount 1 = 0 by omega) with h | h
  · left
    refine ⟨h, by omega, ?_, ?_, ?_⟩ <;> linarith only [ha, hb, hc, hw, hv, h]
  right
  refine ⟨h, by omega, ?_, ?_, ?_⟩ <;> linarith only [ha, hb, hc, hw, hv, h]

theorem six_degenerate (hn : Fintype.card ι = 6) (hr : S.rank = 5)
    (hd : S.DistGE 3) : S.IsDegenerateFor 1 := by
  apply isDegenerateFor_iff_exists_weightCount_pos.mpr
  rcases (six_distribution hn hr hd).2.2.2 with h | h
  · exact ⟨1, by decide, by decide, by omega⟩
  exact ⟨2, by decide, by decide, by omega⟩

/-- Exact price if one also requires nondegeneracy. -/
theorem pure_single_iff (hn : 5 ≤ n) :
    (∃ S : StabCode (Fin n), S.rank ≤ r ∧ S.DistGE 3 ∧ ¬ S.IsDegenerateFor 1) ↔
      SingleFits n r ∧ (n ≠ 6 ∨ 6 ≤ r) := by
  constructor
  · rintro ⟨S, hr, hd, hp⟩
    have h := (leastRank_three_iff hn).mp ((leastRank_le hd).trans hr)
    refine ⟨h, ?_⟩
    by_contra! he
    have hh := ((leastRank_three_iff hn).mp (leastRank_le hd)).volume
    have hr' : 5 ≤ S.rank := by
      by_contra! hr'
      have : 2 ^ S.rank ≤ 16 :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (show S.rank ≤ 4 by omega)
      omega
    exact hp (six_degenerate (by rw [Fintype.card_fin]; omega) (by omega) hd)
  exact fun ⟨h, he⟩ => (h.pure hn he).realize

end StabCode
