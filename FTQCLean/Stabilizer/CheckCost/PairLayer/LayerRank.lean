/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Priority.Region
import FTQCLean.ForMathlib.Coding.SupportBall
import FTQCLean.Pauli.PhaseFree

/-!
# Minimum rank for partial protection of the next layer

Protect every support up through weight `t` and at least `b`
further supports at weight `t+1`. The supports can be chosen by
the code designer, but every Pauli labeling must be correctable.
Both endpoints coincide with the ordinary distance optima. The
packing bound holds across the entire transition, including
degeneracy.
-/

open Finset Symp

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {X : Finset ι}
  {G : Finset (Finset ι)} {n t b c r : ℕ}

/-- Correctability of all supports in a ball recovers distance,
even with degeneracy. -/
theorem CorrectsFamily.distance (h : S.CorrectsFamily G)
    (hg : ∀ U, #U ≤ t → U ∈ G) : S.DistGE (2 * t + 1) := by
  apply distGE_iff_symp.mpr
  intro v hv hw
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_neg_add_eq_of_weight_le (Nat.le_of_lt_succ hw)
  apply correctsErasure_iff_symp.mp (h _ (hg _ ha) _ (hg _ hb))
  exact ⟨hv, mem_supported_iff.mpr (coe_subset.mpr
    (by simpa only [support_neg] using support_add_subset (-a) b))⟩

/-- A single recovery works for every support up to `t` and for
at least `b` supports from the next layer. -/
def LayerBudget (S : StabCode ι) (t b : ℕ) : Prop :=
  ∃ A ⊆ (univ : Finset ι).powersetCard (t + 1),
    b ≤ #A ∧ S.CorrectsFamily (univ.supportBall t ∪ A)

theorem LayerBudget.mono (h : S.LayerBudget t b) (hc : c ≤ b) : S.LayerBudget t c := by
  obtain ⟨A, ha, hb, hg⟩ := h
  exact ⟨A, ha, hc.trans hb, hg⟩

theorem LayerBudget.distance (h : S.LayerBudget t b) : S.DistGE (2 * t + 1) := by
  obtain ⟨A, _, _, hg⟩ := h
  exact hg.distance fun U hu => mem_union.mpr (.inl (mem_supportBall.mpr ⟨subset_univ _, hu⟩))

theorem LayerBudget.zero_iff : S.LayerBudget t 0 ↔ S.DistGE (2 * t + 1) := by
  refine ⟨distance, fun hd => ⟨∅, empty_subset _, le_rfl, ?_⟩⟩
  rw [union_empty]
  intro U hu V hv
  apply correctsErasure_of_card_lt hd
  have := (mem_supportBall.mp hu).2
  have := (mem_supportBall.mp hv).2
  have := card_union_le U V
  omega

theorem LayerBudget.full_iff :
    S.LayerBudget t ((Fintype.card ι).choose (t + 1)) ↔ S.DistGE (2 * (t + 1) + 1) := by
  have hc : #((univ : Finset ι).powersetCard (t + 1)) = (Fintype.card ι).choose (t + 1) := by
    rw [card_powersetCard, card_univ]
  constructor
  · rintro ⟨A, ha, hb, hg⟩
    obtain rfl := eq_of_subset_of_card_le ha (hc.trans_le hb)
    apply hg.distance
    intro U hu
    rw [mem_union, mem_supportBall, mem_powersetCard]
    rcases lt_or_eq_of_le hu with hh | hh
    · exact .inl ⟨subset_univ _, by omega⟩
    exact .inr ⟨subset_univ _, hh⟩
  intro hd
  refine ⟨_, Subset.rfl, hc.ge, ?_⟩
  have hw (U : Finset ι) (hu : U ∈ univ.supportBall t ∪ univ.powersetCard (t + 1)) :
      #U ≤ t + 1 := by
    rcases mem_union.mp hu with h | h
    · exact (mem_supportBall.mp h).2.trans (Nat.le_succ _)
    exact (mem_powersetCard.mp h).2.le
  intro U hu V hv
  apply correctsErasure_of_card_lt hd
  have := hw _ hu
  have := hw _ hv
  have := card_union_le U V
  omega

theorem LayerBudget.packing (h : S.LayerBudget t b) :
    hammingBallCard 2 (Fintype.card ι) t + b ≤ 2 ^ S.rank := by
  obtain ⟨A, ha, hb, hg⟩ := h
  have hd : Disjoint (univ.supportBall t) A := by
    apply disjoint_left.mpr
    intro U hu hh
    have := (mem_supportBall.mp hu).2
    have := (mem_powersetCard.mp (ha hh)).2
    omega
  have hv := hg.packing
  rw [card_union_of_disjoint hd, card_supportBall, card_univ] at hv
  omega

/-- All pairs in a designated region, together with every single. -/
theorem Prioritizes.family (h : S.Prioritizes X 2) :
    S.CorrectsFamily (univ.supportBall 1 ∪ X.powersetCard 2) := by
  have hw (U : Finset ι) (hu : U ∈ univ.supportBall 1 ∪ X.powersetCard 2) :
      #U ≤ 1 ∨ #U ≤ 2 ∧ U ⊆ X := by
    rcases mem_union.mp hu with hh | hh
    · exact .inl (mem_supportBall.mp hh).2
    exact .inr ⟨(mem_powersetCard.mp hh).2.le, (mem_powersetCard.mp hh).1⟩
  exact fun _ hu _ hv => h.union (by decide) (hw _ hu) (hw _ hv)

/-- A designated region contributes all its pairs at once. -/
theorem Prioritizes.pairs (h : S.Prioritizes X 2) : S.LayerBudget 1 ((#X).choose 2) := by
  refine ⟨X.powersetCard 2, ?_, (card_powersetCard _ _).ge, h.family⟩
  intro U hu
  exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hu).2⟩

/-- Minimum redundancy with partial next-layer correction. -/
noncomputable def layerRank (n t b : ℕ) :=
  sInf {r | ∃ S : StabCode (Fin n), S.rank = r ∧ S.LayerBudget t b}

theorem layerRank_attained (hb : b ≤ n.choose (t + 1)) :
    ∃ S : StabCode (Fin n), S.rank = layerRank n t b ∧ S.LayerBudget t b := by
  obtain ⟨S, _, hd⟩ := leastRank_attained n (2 * (t + 1) + 1)
  exact Nat.sInf_mem (s := {r | ∃ S : StabCode (Fin n), S.rank = r ∧ S.LayerBudget t b})
    ⟨S.rank, S, rfl, (LayerBudget.full_iff.mpr hd).mono (by simpa)⟩

theorem layerRank_le {S : StabCode (Fin n)} (h : S.LayerBudget t b) : layerRank n t b ≤ S.rank :=
  Nat.sInf_le (s := {r | ∃ S : StabCode (Fin n), S.rank = r ∧ S.LayerBudget t b}) ⟨S, rfl, h⟩

theorem layerRank_mono (hc : c ≤ n.choose (t + 1)) (hb : b ≤ c) :
    layerRank n t b ≤ layerRank n t c := by
  obtain ⟨S, hs, h⟩ := layerRank_attained hc
  exact (layerRank_le (h.mono hb)).trans_eq hs

theorem layerRank_zero (n t : ℕ) : layerRank n t 0 = leastRank n (2 * t + 1) := by
  simp only [layerRank, leastRank, LayerBudget.zero_iff]

theorem layerRank_full (n t : ℕ) :
    layerRank n t (n.choose (t + 1)) = leastRank n (2 * (t + 1) + 1) := by
  have he (S : StabCode (Fin n)) : S.LayerBudget t (n.choose (t + 1)) ↔
      S.DistGE (2 * (t + 1) + 1) := by simpa using LayerBudget.full_iff (S := S) (t := t)
  simp only [layerRank, leastRank, he]

theorem layerRank_packing (hb : b ≤ n.choose (t + 1)) :
    hammingBallCard 2 n t + b ≤ 2 ^ layerRank n t b := by
  obtain ⟨S, hs, h⟩ := layerRank_attained hb
  simpa [hs] using h.packing

end StabCode
