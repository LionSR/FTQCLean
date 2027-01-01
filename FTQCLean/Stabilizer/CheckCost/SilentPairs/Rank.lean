/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.SilentPairs
import FTQCLean.Stabilizer.CheckCost.Redundancy.RankOptimum
import FTQCLean.Symplectic.EmbedSites

/-!
# Minimum redundancy with a limited number of silent pairs

This is a joint optimization over stabilizer codes and flagged
decoders that must correct all singles. The decoder is eliminated
by `StabCode.Memory.silent_budget_iff`. Both endpoints are exact.
The cost of fixing an extra site is at most one check.
-/

open Finset Symp

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {S : StabCode ι} {T : StabCode κ}
  {n m b r : ℕ}

/-- If a restriction keeps every dangerous collision, then
no silent support is lost under restriction. -/
theorem silentPairs_project (hs : S.DistGE 3) (f : ι ↪ κ)
    (h : ∀ a b, weight a = 2 → weight b ≤ 1 → T.Confused a b →
      S.Confused (comap f a) (comap f b)) :
    #T.silentPairs ≤ #S.silentPairs := by
  classical
  refine le_trans (card_le_card (t := S.silentPairs.image (fun U => U.map f)) ?_) card_image_le
  intro U hu
  obtain ⟨hc, a, b, rfl, hb, he⟩ := mem_silentPairs.mp hu
  have hh := h a b hc hb he
  change weight a = 2 at hc
  have ha : weight (comap f a) = 2 := by
    have := hh.cost hs
    have := weight_comap_le f a
    have := weight_comap_le f b
    omega
  refine mem_image.mpr ⟨_, mem_silentPairs.mpr
    ⟨ha, _, _, rfl, (weight_comap_le f b).trans hb, hh⟩, ?_⟩
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    simpa only [mem_support, comap_apply_inl, comap_apply_inr] using hi
  rw [card_map, ← weight, ← weight, hc, ha]

theorem DistGE.silentPairs_reindex (hs : S.DistGE 3) (e : ι ≃ κ) :
    #(S.reindex e).silentPairs ≤ #S.silentPairs := by
  apply silentPairs_project hs e.toEmbedding
  intro a b _ _ h
  obtain ⟨a, rfl⟩ := (Symp.reindex (K := F2) e).surjective a
  obtain ⟨b, rfl⟩ := (Symp.reindex (K := F2) e).surjective b
  change S.Confused ((Symp.reindex e).symm _) ((Symp.reindex e).symm _)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  unfold Confused at h
  rw [← map_sub, mem_hat_reindex] at h
  refine ⟨mem_dual.mpr ?_, h.2⟩
  intro w hw
  have := mem_dual.mp h.1 _ ((mem_hat_reindex e).mpr hw)
  rwa [form_reindex] at this

/-- A distance-four auxiliary register introduces no new
vulnerable pairs across the two blocks or inside the auxiliary. -/
theorem silentPairs_sum (hs : S.DistGE 3) (ht : T.DistGE 4) :
    #(S.directSum T).silentPairs ≤ #S.silentPairs := by
  apply silentPairs_project hs (Function.Embedding.inl)
  intro a b ha hb h
  unfold Confused at h
  rw [hat_directSum, mem_sumHat] at h
  change S.Confused (fst a) (fst b)
  rw [Confused, ← map_sub]
  refine ⟨fst_mem_dual h.1, fun hh => h.2 ⟨hh, distGE_iff_symp.mp ht _ (snd_mem_dual h.1) ?_⟩⟩
  have hw := weight_sumElim (fst (a - b)) (snd (a - b))
  rw [sumElim_fst_snd] at hw
  have h₁ := weight_add_le a (-b)
  rw [← sub_eq_add_neg, weight_neg] at h₁
  omega

/-- Minimum check count with mandatory single correction
and at most `b` silent double-error supports. -/
noncomputable def silentRank (n b : ℕ) :=
  sInf {r | ∃ S : StabCode (Fin n), S.rank = r ∧ S.DistGE 3 ∧ #S.silentPairs ≤ b}

theorem silentRank_attained (n b : ℕ) :
    ∃ S : StabCode (Fin n), S.rank = silentRank n b ∧ S.DistGE 3 ∧ #S.silentPairs ≤ b := by
  obtain ⟨S, _, hs⟩ := leastRank_attained n 4
  refine Nat.sInf_mem (s := {r | ∃ S : StabCode (Fin n), S.rank = r ∧ S.DistGE 3 ∧
    #S.silentPairs ≤ b}) ⟨S.rank, S, rfl, ?_, by simp [hs.no_silentPairs]⟩
  exact distGE_iff_symp.mpr fun v hv hw => distGE_iff_symp.mp hs v hv (by omega)

theorem silentRank_le {S : StabCode (Fin n)} (hs : S.DistGE 3) (hb : #S.silentPairs ≤ b) :
    silentRank n b ≤ S.rank :=
  Nat.sInf_le (s := {r | ∃ S : StabCode (Fin n), S.rank = r ∧ S.DistGE 3 ∧
    #S.silentPairs ≤ b}) ⟨S, rfl, hs, hb⟩

theorem silentRank_iff :
    silentRank n b ≤ r ↔
      ∃ S : StabCode (Fin n), S.rank ≤ r ∧ S.DistGE 3 ∧ #S.silentPairs ≤ b := by
  constructor
  · obtain ⟨S, he, hs, hb⟩ := silentRank_attained n b
    exact fun h => ⟨S, he.trans_le h, hs, hb⟩
  rintro ⟨S, hr, hs, hb⟩
  exact (silentRank_le hs hb).trans hr

theorem silentRank_anti (n : ℕ) : Antitone (silentRank n) := by
  intro a b hab
  obtain ⟨S, he, hs, hh⟩ := silentRank_attained n a
  exact (silentRank_le hs (hh.trans hab)).trans_eq he

theorem silentRank_zero (n : ℕ) : silentRank n 0 = leastRank n 4 := by
  apply le_antisymm
  · obtain ⟨S, he, hs⟩ := leastRank_attained n 4
    exact silentRank_iff.mpr ⟨S, he.le, distGE_iff_symp.mpr
      (fun v hv hw => distGE_iff_symp.mp hs v hv (by omega)), by simp [hs.no_silentPairs]⟩
  obtain ⟨S, he, hs, hb⟩ := silentRank_attained n 0
  have h₄ := (no_silentPairs_iff hs).mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero hb))
  exact (leastRank_le h₄).trans_eq he

theorem silentRank_all (h : n.choose 2 ≤ b) : silentRank n b = leastRank n 3 := by
  apply le_antisymm
  · obtain ⟨S, he, hs⟩ := leastRank_attained n 3
    exact (silentRank_le hs (S.silentPairs_le.trans (by simpa))).trans_eq he
  obtain ⟨S, he, hs, _⟩ := silentRank_attained n b
  exact (leastRank_le hs).trans_eq he

theorem silentRank_pad (hm : m ≤ n) : silentRank n b ≤ silentRank m b + (n - m) := by
  induction n, hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    obtain ⟨S, he, hs, hb⟩ := silentRank_attained n b
    let e : Fin n ⊕ Unit ≃ Fin (n + 1) := Fintype.equivOfCardEq (by simp)
    let T := S.directSum zeroCode
    have ht : T.DistGE 3 := distGE_directSum hs (distGE_zeroCode 4)
    have hh := (ht.silentPairs_reindex e).trans ((silentPairs_sum hs (distGE_zeroCode 4)).trans hb)
    apply (silentRank_le (ht.reindex e) hh).trans
    rw [rank_reindex]
    have hk := T.rank_add_numLogical
    have hs' := S.rank_add_numLogical
    simp only [T, numLogical_directSum, numLogical_zeroCode, Fintype.card_sum, Fintype.card_unit,
      Fintype.card_fin] at hk hs'
    unfold T
    omega

end StabCode
