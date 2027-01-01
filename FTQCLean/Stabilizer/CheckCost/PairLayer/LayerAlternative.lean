/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairLayer.LayerPacking
import FTQCLean.Stabilizer.CheckCost.Incidence.LocalHamming

/-!
# The price of a collision in the next layer

At high rate, one short stabilizer can already cost too much.
Combine the local Hamming bound with labeled packing to control
even a very small number of additional supports. There is no
condition on maximum incidence.
-/

open Finset Symp QCode

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}
  {X : Finset ι} {n b t r : ℕ}

/-- The full label price or at least twice the smaller ball on
the sites outside a short stabilizer. -/
theorem LayerBudget.alternative (h : S.LayerBudget t b) (hn : 8 * t + 1 ≤ Fintype.card ι) :
    volume t (Fintype.card ι) + b * 3 ^ (t + 1) ≤ 2 ^ S.rank ∨
    2 * volume t (Fintype.card ι - 2 * (t + 1)) ≤ 2 ^ S.rank := by
  have hd := h.distance
  obtain ⟨A, ha, hb, hg⟩ := h
  let G := univ.supportBall t ∪ A
  by_cases hp : SeparatesLabels S.hat G
  · left
    have hi := hp.packing
    unfold G at hi
    rw [← labelCount_eq, labelCount_add ha, labelCount_ball,
      card_univ, ZMod.card] at hi
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _).trans hi
  right
  unfold SeparatesLabels at hp
  push Not at hp
  obtain ⟨v, hv, w, hw, he, hh⟩ := hp
  have hs := hg.separates _ hv _ hw he
  have hu : G ⊆ (univ : Finset ι).supportBall (t + 1) := by
    rw [supportBall_step]
    exact union_subset_union Subset.rfl ha
  have hl : #(v - w).support ≤ 2 * (t + 1) := by
    have h₁ : weight v ≤ t + 1 := (mem_supportBall.mp (hu hv)).2
    have h₂ : weight w ≤ t + 1 := (mem_supportBall.mp (hu hw)).2
    have := weight_add_le v (-w)
    rw [← sub_eq_add_neg, weight_neg] at this
    change weight (v - w) ≤ _
    omega
  exact Symp.local_hamming_bound_of_le (distGE_iff_symp.mp hd) hl
    (one_le_localRank hs (sub_ne_zero.mpr hh)) (by omega)

/-- At rank below the collision threshold, every protected pair
must pay for nine labels, however few such pairs are requested. -/
theorem LayerBudget.pair_alternative (h : S.LayerBudget 1 b) (hn : 9 ≤ Fintype.card ι) :
    1 + 3 * Fintype.card ι + 9 * b ≤ 2 ^ S.rank ∨
    2 * (1 + 3 * (Fintype.card ι - 4)) ≤ 2 ^ S.rank := by
  have he (n) : volume 1 n = 1 + 3 * n := by simp [volume, sum_range_succ]
  have hv := h.alternative hn
  rw [he, he, mul_comm b] at hv
  exact hv

theorem layerRank_pair_alternative (hn : 9 ≤ n) (hb : b ≤ n.choose 2) :
    1 + 3 * n + 9 * b ≤ 2 ^ layerRank n 1 b ∨
    2 * (1 + 3 * (n - 4)) ≤ 2 ^ layerRank n 1 b := by
  obtain ⟨S, hs, h⟩ := layerRank_attained (t := 1) hb
  simpa [hs] using h.pair_alternative (by simpa)

/-- At least the one-error Hamming price. This includes the
zero-logical-qubit case. -/
theorem layerRank_single_price (hn : 9 ≤ n) (hb : b ≤ n.choose 2) :
    1 + 3 * n ≤ 2 ^ layerRank n 1 b := by
  rcases layerRank_pair_alternative hn hb with h | h <;> omega

/-- Special case of the alternative for a proposed rank cap. -/
theorem layerRank_needed (hn : 9 ≤ n) (hb : b ≤ n.choose 2)
    (hc : 2 ^ r < 2 * (1 + 3 * (n - 4))) (hl : layerRank n 1 b ≤ r) :
    1 + 3 * n + 9 * b ≤ 2 ^ r := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  rcases layerRank_pair_alternative hn hb with h | h <;> omega

end StabCode
