/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairLayer.LayerPivots
import FTQCLean.Stabilizer.CheckCost.PairLayer.LayerAlternative
import FTQCLean.Codes.Quantum.Hamming.Family

/-!
# An entire star in the next error layer

Add a single stabilized site. Every additional support containing
it is correctable and the payload is unchanged. At one site above
a perfect length this achieves the optimal single-error rank and
twice as many labeled errors as there are addresses. The center
carries no logical information.
-/

open Finset Symp Function

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}
  {n t b r : ℕ} {i : ι}

/-- All `(t+1)`-sets containing the center. -/
def starLayer (i : ι) (t : ℕ) :=
  ((univ : Finset ι).powersetCard (t + 1)).filter (i ∈ ·)

theorem starLayer_card (i : ι) (t : ℕ) :
    #(starLayer i t) = (Fintype.card ι - 1).choose t := by
  have hh := card_filter_powersetCard_subset {i} (univ : Finset ι) (t + 1)
    (subset_univ _) (by simp)
  simpa [starLayer] using hh

/-- Correcting at most `t` unknown locations off a center, with
unrestricted error on the center itself. -/
def CoversStar (S : StabCode ι) (i : ι) (t : ℕ) : Prop :=
  ∀ v ∈ Symp.dual S.hat, #(v.support.erase i) ≤ 2 * t → v ∈ S.hat

theorem CoversStar.union (h : S.CoversStar i t) {U V : Finset ι}
    (hu : #(U.erase i) ≤ t) (hv : #(V.erase i) ≤ t) :
    S.CorrectsErasure (U ∪ V) := by
  apply correctsErasure_iff_symp.mpr
  rintro v ⟨hd, hs⟩
  apply h _ hd
  apply le_trans (card_le_card (erase_subset_erase i (coe_subset.mp (mem_supported_iff.mp hs))))
  rw [erase_union_distrib, two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add hu hv)

theorem CoversStar.family (h : S.CoversStar i t) :
    S.CorrectsFamily (univ.supportBall t ∪ starLayer i t) := by
  have hh (U) (hu : U ∈ univ.supportBall t ∪ starLayer i t) : #(U.erase i) ≤ t := by
    rcases mem_union.mp hu with hU | hU
    · exact (card_le_card (erase_subset i U)).trans (mem_supportBall.mp hU).2
    obtain ⟨hc, he⟩ := mem_filter.mp hU
    rw [card_erase_of_mem he, (mem_powersetCard.mp hc).2, Nat.add_sub_cancel]
  exact fun U hu V hv => h.union (hh U hu) (hh V hv)

theorem CoversStar.budget (h : S.CoversStar i t) :
    S.LayerBudget t ((Fintype.card ι - 1).choose t) :=
  ⟨_, filter_subset _ _, (starLayer_card i t).ge, h.family⟩

/-- No increase in payload or new logical degree of freedom
is claimed for the added site. -/
theorem add_star {S : StabCode (Fin n)} (hd : S.DistGE (2 * t + 1)) :
    ∃ (T : StabCode (Fin (n + 1))) (i : Fin (n + 1)),
      T.rank ≤ S.rank + 1 ∧ T.CoversStar i t := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := Fintype.equivOfCardEq (by simp)
  obtain ⟨A, _, ha⟩ := leastRank_attained 1 2
  refine ⟨(S.directSum A).reindex e, e (.inr 0), ?_, ?_⟩
  · rw [rank_reindex, rank, hat_directSum, finrank_sumHat]
    have hh := A.rank_add_numLogical
    rw [Fintype.card_fin] at hh
    exact Nat.add_le_add_left (show A.rank ≤ 1 by omega) _
  intro v hv hw
  obtain ⟨v, rfl⟩ := (Symp.reindex (K := F2) e).surjective v
  have he : (Symp.reindex e v).support = v.support.map e.toEmbedding := by
    ext j
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [show e j = e.toEmbedding j from rfl, mem_map']
    simp
  rw [he, show e (.inr 0) = e.toEmbedding (.inr 0) from rfl, ← Finset.map_erase, card_map] at hw
  have hg : v ∈ Symp.dual (S.directSum A).hat := mem_dual.mpr fun w hh =>
    (form_reindex e w v).symm.trans (mem_dual.mp hv _ ((mem_hat_reindex e).mpr hh))
  apply (mem_hat_reindex e).mpr
  rw [hat_directSum] at hg ⊢
  refine mem_sumHat.mpr ⟨distGE_iff_symp.mp hd _ (fst_mem_dual hg) ?_,
    distGE_iff_symp.mp ha _ (snd_mem_dual hg) ?_⟩
  · apply Nat.lt_succ_of_le
    apply le_trans _ hw
    unfold weight
    rw [← card_map (f := (Embedding.inl : Fin n ↪ Fin n ⊕ Fin 1))]
    apply card_le_card
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hj
    exact mem_erase.mpr ⟨by simp, by simpa [fst] using hk⟩
  have hh := weight_le_card (snd v)
  simpa using lt_of_le_of_lt hh (show Fintype.card (Fin 1) < 2 by simp)

theorem layerRank_star (n t : ℕ) :
    layerRank (n + 1) t (n.choose t) ≤ leastRank n (2 * t + 1) + 1 := by
  obtain ⟨S, hr, hd⟩ := leastRank_attained n (2 * t + 1)
  obtain ⟨T, i, ht, hh⟩ := add_star hd
  have hc := hh.budget
  rw [Fintype.card_fin, Nat.add_sub_cancel] at hc
  exact (layerRank_le hc).trans (by rwa [← hr])

/-- One site past a perfect length, every pair incident to the
new site comes at the optimal single-error price. -/
theorem layerRank_star_perfect (hr : 3 ≤ r) (hn : 3 * n + 1 = 4 ^ r) (hb : b ≤ n) :
    layerRank (n + 1) 1 b = 2 * r + 1 := by
  have hl : 64 ≤ 4 ^ r := Nat.pow_le_pow_right (by decide : 0 < 4) hr
  have hx : n ≤ (n + 1).choose 2 := by
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
    omega
  have hh := layerRank_single_price (by omega : 9 ≤ n + 1) (hb.trans hx)
  have he : 4 ^ r = 2 ^ (2 * r) := by rw [pow_mul]; rfl
  apply le_antisymm
  · obtain ⟨S, hk, hd⟩ := QuantumHamming.exists_stabCode (by omega : 2 ≤ r) hn
    have hp := S.rank_add_numLogical
    rw [Fintype.card_fin] at hp
    have h₁ := layerRank_star n 1
    rw [Nat.choose_one_right] at h₁
    have h₂ := leastRank_le (S := S) (d := 3) (by rw [← le_distance_iff, hd]; norm_num)
    exact ((layerRank_mono hx hb).trans h₁).trans (by change leastRank n 3 + 1 ≤ _; omega)
  by_contra! h
  have := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show layerRank (n + 1) 1 b ≤ 2 * r by omega)
  omega

/-- For any graph with full singleton coverage, at most `n-1`
pairs can be covered at this address count. -/
theorem LayerBudget.star_cap (h : S.LayerBudget 1 b) (hn : 18 ≤ Fintype.card ι)
    (hr : 2 ^ S.rank + 4 ≤ 6 * Fintype.card ι) : b < Fintype.card ι := by
  have hx := h.pivot (k := 1) (by omega)
  omega

/-- Exactly how many pairs fit one site above a perfect length.
The lower bound allows arbitrary pairs, including those that
do not form a star. -/
theorem layerRank_star_iff (hr : 3 ≤ r) (hn : 3 * n + 1 = 4 ^ r)
    (hb : b ≤ (n + 1).choose 2) :
    layerRank (n + 1) 1 b ≤ 2 * r + 1 ↔ b ≤ n := by
  refine ⟨?_, fun h => (layerRank_star_perfect hr hn h).le⟩
  intro hh
  obtain ⟨S, hs, h⟩ := layerRank_attained (t := 1) hb
  have hl : 64 ≤ 4 ^ r := Nat.pow_le_pow_right (by decide : 0 < 4) hr
  have hv := Nat.pow_le_pow_right (by decide : 0 < 2) (hs.trans_le hh)
  rw [pow_succ, pow_mul, show 2 ^ 2 = 4 by rfl] at hv
  have he := h.star_cap (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at he
  omega

/-- The complete star has exactly twice as many labeled errors
as there are syndromes at the optimal rank. -/
theorem star_double (hr : 3 ≤ r) (hn : 3 * n + 1 = 4 ^ r) :
    1 + 3 * (n + 1) + 9 * n = 2 * 2 ^ layerRank (n + 1) 1 n := by
  rw [layerRank_star_perfect hr hn le_rfl, pow_succ, pow_mul, show 2 ^ 2 = 4 by rfl]
  omega

end StabCode
