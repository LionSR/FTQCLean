/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.WeightFloor.GramGap
import FTQCLean.Stabilizer.CheckCost.Incidence.CheckBudget
import FTQCLean.Stabilizer.CodeFamilies.GottesmanFamily
import FTQCLean.Stabilizer.Bounds.DegenerateHamming
import FTQCLean.Stabilizer.Bounds.ShadowEnumerator
import FTQCLean.Stabilizer.CheckCost.Redundancy.RankOptimum

/-!
# The exact obstruction for one arbitrary qubit error

Necessity in Yu, Bierbrauer, Dong, Chen and Oh, *All the stabilizer
codes of distance 3*, arXiv:0901.1968, Theorem 1. Use the number of
unused binary syndromes to express both parities of the redundancy
in one formula. This proof handles degeneracy via the local packing
bound of `DegenerateHamming` and a shadow certificate at length seven.
-/

open Finset F2.WeightFloor Symp.Checks

namespace F2.WeightFloor

theorem GramZero.complement {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : Finset (κ → F2)} (h : GramZero T) (hr : 3 ≤ Fintype.card κ) :
    GramZero Tᶜ := by
  intro i j
  have hu : ∑ x : κ → F2, x i * x j = 0 := by
    simpa using StabCode.Gottesman.sum_affine_mul (V := κ → F2)
      (by rwa [Module.finrank_pi]) (LinearMap.proj i) (LinearMap.proj j) 0 0
  have ht := sum_compl_add_sum T (fun x => x i * x j)
  rwa [h i j, add_zero, hu] at ht

end F2.WeightFloor

namespace StabCode

variable {ι : Type*} [Fintype ι] {S : StabCode ι} {n r s : ℕ}

/-- Exactly the numerical condition on a check budget from Yu et al.,
Theorem 1, expressed in terms of the space left after `3n+1` labels.
At least five physical qubits are understood. -/
def SingleFits (n r : ℕ) : Prop :=
  2 ^ r = 3 * n + 1 ∨ 2 ^ r = 3 * n + 8 ∨ 3 * n + 12 ≤ 2 ^ r

instance (n r : ℕ) : Decidable (SingleFits n r) := by unfold SingleFits; infer_instance

theorem SingleFits.volume (h : SingleFits n r) : 3 * n + 1 ≤ 2 ^ r := by
  unfold SingleFits at h
  omega

theorem SingleFits.next (hn : 5 ≤ n) (h : 3 * n + 1 ≤ 2 ^ r) :
    SingleFits n (r + 1) := by
  right
  right
  rw [pow_succ]
  omega

theorem SingleFits.mono (h : SingleFits n r) (hn : 5 ≤ n) (hs : r ≤ s) :
    SingleFits n s := by
  induction s, hs using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact next hn ih.volume

theorem SingleFits.necessary_rank (hn : 5 ≤ n) (h : SingleFits n r) : 4 ≤ r := by
  have := h.volume
  by_contra! hr
  have : 2 ^ r ≤ 8 := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 3 by omega)
  omega

/-- The self-orthogonal matrix of missing syndromes rules out
all six exceptional hole counts of Yu et al., Section IV. -/
theorem singleFits_of_pure (hn : 5 ≤ Fintype.card ι)
    (hd : S.DistGE 3) (hp : ¬ S.IsDegenerateFor 1) : SingleFits (Fintype.card ι) S.rank := by
  obtain ⟨M, hb⟩ := S.exists_isBasis
  let g := fun j => (M j).toSymp
  have hs : Separate g := hb.isGeneratedBy.separate hd hp
  have ho : ∀ j k, Symp.form (g j) (g k) = 0 := fun j k =>
    Symp.mem_dual.mp (S.hat_le_dual (toSymp_mem_hat (hb.isGeneratedBy.mem k))) _
      (toSymp_mem_hat (hb.isGeneratedBy.mem j))
  have ht := card_add_card_compl (syndromes g)
  rw [hs.card, Fintype.card_fun, Fintype.card_fin, ZMod.card] at ht
  have hr : 3 ≤ Fintype.card (Fin S.rank) := by
    rw [Fintype.card_fin]
    by_contra! hr
    have : 2 ^ S.rank ≤ 4 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show S.rank ≤ 2 by omega)
    omega
  have := ((hs.gram ho).complement hr).gap (by simpa using zero_mem_syndromes g)
  have h₃ : ¬ 3 ∣ 2 ^ S.rank := fun h =>
    (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  unfold SingleFits
  omega

/-- More than ten addresses to spare for any degenerate code.
The inequality itself counts labels with multiplicity. -/
theorem degenerate_single_margin (hn : 5 ≤ Fintype.card ι) (hd : S.DistGE 3)
    (he : S.IsDegenerateFor 1) : 3 * Fintype.card ι + 12 ≤ 2 ^ S.rank := by
  have hh := degenerate_hamming_rank hd he
  simp [QCode.volume, sum_range_succ] at hh
  have hr : 5 ≤ S.rank := by
    by_contra! hr
    have : 2 ^ S.rank ≤ 16 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show S.rank ≤ 4 by omega)
    omega
  have : 32 ≤ 2 ^ S.rank := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  by_cases h : Fintype.card ι = 7
  · have hr' : 6 ≤ S.rank := by
      by_contra! hr'
      have := S.rank_add_numLogical
      exact S.not_distGE_three_of_card_seven h (by omega) hd
    have : 64 ≤ 2 ^ S.rank := Nat.pow_le_pow_right (by decide : 0 < 2) hr'
    omega
  omega

/-- Necessity in Yu et al., arXiv:0901.1968, Theorem 1, with
`DistGE 3` and arbitrary stabilizer degeneracy. -/
theorem DistGE.singleFits (hd : S.DistGE 3) (hn : 5 ≤ Fintype.card ι) :
    SingleFits (Fintype.card ι) S.rank := by
  by_cases he : S.IsDegenerateFor 1
  · exact .inr (.inr (degenerate_single_margin hn hd he))
  exact singleFits_of_pure hn hd he

theorem singleFits_of_leastRank (hn : 5 ≤ n) (hr : leastRank n 3 ≤ r) : SingleFits n r := by
  obtain ⟨S, hs, hd⟩ := leastRank_attained n 3
  have h := hd.singleFits (by simpa)
  rw [Fintype.card_fin, hs] at h
  exact h.mono hn hr

end StabCode
