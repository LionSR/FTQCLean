/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.BallIncidence
import FTQCLean.Stabilizer.CheckCost.PairLayer.LayerRank

/-!
# Hamming bounds for partially covered layers

If the requested part of the next layer is large compared with
the number of labeled errors touching any one site, degeneracy
cannot improve on labeled packing. This applies to an arbitrary
set of at least `28n` pairs. For pairs inside a single region,
the region need only contain 56 sites, regardless of block size.
-/

open Finset Symp QCode

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}
  {X : Finset ι} {n b t L : ℕ}

theorem LayerBudget.labeled (h : S.LayerBudget t b)
    (hv : 3 ^ (t + 1) * (volume t (Fintype.card ι) + b * 3 ^ (t + 1)) +
      2 ^ L * (L * (2 * (t + 1) * (3 * volume t (Fintype.card ι - 1)))) ≤
      2 ^ L * (volume t (Fintype.card ι) + b * 3 ^ (t + 1))) :
    volume t (Fintype.card ι) + b * 3 ^ (t + 1) ≤ 2 ^ S.rank := by
  obtain ⟨A, ha, hb, hg⟩ := h
  obtain ⟨B, hs, he⟩ := exists_subset_card_eq hb
  have hc : S.CorrectsFamily (univ.supportBall t ∪ B) :=
    fun U hu V hv => hg _ (union_subset_union Subset.rfl hs hu) _
      (union_subset_union Subset.rfl hs hv)
  have hl := hs.trans ha
  have hw : univ.supportBall t ∪ B ⊆ (univ : Finset ι).supportBall (t + 1) := by
    rw [supportBall_step]
    exact union_subset_union Subset.rfl hl
  have hd := (incidence_ball univ t).mono hw
  rw [card_univ] at hd
  have ht := hc.separates.labeled (fun U hu => (mem_supportBall.mp (hw hu)).2) hd L
  rw [labelCount_add hl, labelCount_ball, card_univ, he] at ht
  exact ht hv

/-- Any choice of pairs at sufficient density, even a highly
irregular one, must pay for all nine nontrivial labels per pair. -/
theorem LayerBudget.pair_volume (h : S.LayerBudget 1 b) (hb : 28 * Fintype.card ι ≤ b) :
    1 + 3 * Fintype.card ι + 9 * b ≤ 2 ^ S.rank := by
  by_cases hn : Fintype.card ι = 0
  · obtain ⟨A, ha, hl, _⟩ := h
    have hv := hl.trans (card_le_card ha)
    rw [card_powersetCard, card_univ, hn] at hv
    have hz : b = 0 := Nat.eq_zero_of_le_zero (by simpa using hv)
    simp only [hn, hz, mul_zero, add_zero]
    exact Nat.one_le_two_pow
  have he (n) : volume 1 n = 1 + 3 * n := by simp [volume, sum_range_succ]
  have hv := h.labeled (L := 5)
  rw [he, he] at hv
  norm_num at hv
  omega

theorem layerRank_pair_volume (hb : b ≤ n.choose 2) (hd : 28 * n ≤ b) :
    1 + 3 * n + 9 * b ≤ 2 ^ layerRank n 1 b := by
  obtain ⟨S, hs, h⟩ := layerRank_attained (t := 1) hb
  simpa [hs] using h.pair_volume (by simpa)

theorem Prioritizes.volume (h : S.Prioritizes X 2)
    (hv : 28 * (3 + (#X - 1) * 9) ≤ 1 + 3 * Fintype.card ι + 9 * (#X).choose 2) :
    1 + 3 * Fintype.card ι + 9 * (#X).choose 2 ≤ 2 ^ S.rank := by
  have ha : X.powersetCard 2 ⊆ (univ : Finset ι).powersetCard (1 + 1) := by
    intro U hu
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hu).2⟩
  have hd : Disjoint (univ.supportBall 1) (X.powersetCard 2) := by
    apply disjoint_left.mpr
    intro U hu hh
    have := (mem_supportBall.mp hu).2
    have := (mem_powersetCard.mp hh).2
    omega
  have he := (incidence_ball univ 0).union (incidence_layer X 1) hd
  have hw : univ.supportBall 1 ∪ X.powersetCard 2 ⊆ (univ : Finset ι).supportBall (1 + 1) := by
    rw [supportBall_step _ 1]
    exact union_subset_union Subset.rfl ha
  have ht := h.family.separates.doubles (fun U hu => (mem_supportBall.mp (hw hu)).2) he
  rw [labelCount_add ha, labelCount_ball, card_univ, card_powersetCard] at ht
  simp only [QCode.volume, sum_range_succ, sum_range_zero, zero_add, pow_zero,
    Nat.choose_zero_right, one_mul, pow_one, Nat.choose_one_right] at ht
  norm_num at ht
  exact (show 1 + 3 * Fintype.card ι + 9 * (#X).choose 2 =
    1 + 3 * Fintype.card ι + (#X).choose 2 * 9 by ring).trans_le (ht (by omega))

/-- Full Hamming prices for a sufficiently large designated
region. No minimum number of logical qubits is required. -/
theorem Prioritizes.packing (h : S.Prioritizes X 2) (hx : 56 ≤ #X) :
    1 + 3 * Fintype.card ι + 9 * (#X).choose 2 ≤ 2 ^ S.rank := by
  apply h.volume
  have he : (#X).choose 2 * 2 = #X * (#X - 1) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ #X), Nat.choose_one_right] using
      (Nat.add_one_mul_choose_eq (#X - 1) 1).symm
  have hn := card_le_univ X
  generalize #X = x at *
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hx
  rw [show 56 + a - 1 = 55 + a by omega] at he ⊢
  nlinarith

end StabCode
