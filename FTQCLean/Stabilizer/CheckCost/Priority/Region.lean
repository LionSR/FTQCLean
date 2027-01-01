/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Priority.JointSupports
import FTQCLean.Stabilizer.CheckCost.Redundancy.RankOptimum
import Mathlib.Logic.Equiv.Fintype

/-!
# A designated region with enhanced error correction

A new two-level promise. Correct any one-site fault anywhere and
up to `t` unknown Pauli errors in `X`, with a single decoder and
no notice of which case occurred. We use a slightly stronger
erasure condition which is convenient for composition.
-/

open Finset Symp Function

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {S : StabCode ι} {T : StabCode κ} {X Y : Finset ι} {t m n : ℕ}

/-- Every erasure of two sites, and every erasure of up to `2t`
sites with at most one outside the designated region. -/
def Prioritizes (S : StabCode ι) (X : Finset ι) (t : ℕ) : Prop :=
  ∀ v ∈ Symp.dual S.hat, weight v ≤ 2 ∨ weight v ≤ 2 * t ∧ #(v.support \ X) ≤ 1 → v ∈ S.hat

theorem DistGE.prioritizes (h : S.DistGE (2 * t + 1)) (ht : 0 < t) (X : Finset ι) :
    S.Prioritizes X t := by
  intro v hv hw
  exact distGE_iff_symp.mp h _ hv (by omega)

theorem Prioritizes.three (h : S.Prioritizes X t) : S.DistGE 3 :=
  distGE_iff_symp.mpr fun v hv hw => h v hv (.inl (by omega))

theorem Prioritizes.mono (h : S.Prioritizes X t) (hy : Y ⊆ X) : S.Prioritizes Y t := by
  intro v hv hw
  apply h _ hv
  exact hw.imp_right fun hh =>
    ⟨hh.1, (card_le_card (sdiff_subset_sdiff Subset.rfl hy)).trans hh.2⟩

/-- Allowed inputs may mix the two promises across the two
sides of a decoder ambiguity. -/
theorem Prioritizes.union (h : S.Prioritizes X t) (ht : 0 < t) {U V : Finset ι}
    (hu : #U ≤ 1 ∨ #U ≤ t ∧ U ⊆ X) (hv : #V ≤ 1 ∨ #V ≤ t ∧ V ⊆ X) :
    S.CorrectsErasure (U ∪ V) := by
  apply correctsErasure_iff_symp.mpr
  rintro v ⟨hd, hs⟩
  have hh := coe_subset.mp (mem_supported_iff.mp hs)
  have he : weight v ≤ #U + #V := (card_le_card hh).trans (card_union_le U V)
  apply h _ hd
  rcases hu with hu | ⟨hu, hU⟩ <;> rcases hv with hv | ⟨hv, hV⟩
  · exact .inl (by omega)
  · refine .inr ⟨by omega, (card_le_card ?_).trans hu⟩
    intro i hi
    exact (mem_union.mp (hh (mem_sdiff.mp hi).1)).resolve_right
      fun h => (mem_sdiff.mp hi).2 (hV h)
  · refine .inr ⟨by omega, (card_le_card ?_).trans hv⟩
    intro i hi
    exact (mem_union.mp (hh (mem_sdiff.mp hi).1)).resolve_left
      fun h => (mem_sdiff.mp hi).2 (hU h)
  · refine .inr ⟨by omega, ?_⟩
    rw [sdiff_eq_empty_iff_subset.mpr (hh.trans (union_subset hU hV)), card_empty]
    decide

theorem Prioritizes.reindex (h : S.Prioritizes X t) (e : ι ≃ κ) :
    (S.reindex e).Prioritizes (X.map e.toEmbedding) t := by
  intro v hd hw
  obtain ⟨v, rfl⟩ := (Symp.reindex (K := F2) e).surjective v
  have he : (Symp.reindex e v).support = v.support.map e.toEmbedding := by
    ext j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [show e i = e.toEmbedding i from rfl, mem_map']
    simp
  rw [weight_reindex, he, ← Finset.map_sdiff, card_map] at hw
  apply (mem_hat_reindex e).mpr
  apply h _ _ hw
  exact mem_dual.mpr fun w hh => (form_reindex e w v).symm.trans
    (mem_dual.mp hd _ ((mem_hat_reindex e).mpr hh))

/-- The protected sites may be prescribed by the caller. -/
theorem Prioritizes.select (h : S.Prioritizes X t) (hy : #Y ≤ #X) :
    ∃ T : StabCode ι, T.rank = S.rank ∧ T.Prioritizes Y t := by
  obtain ⟨u⟩ := Embedding.nonempty_of_card_le (α := ↥Y) (β := ↥X) (by simpa)
  let f : Y → ι := fun y => (u y).val
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair f Subtype.val
    (Subtype.val_injective.comp u.injective) Subtype.val_injective
  refine ⟨_, rank_reindex e S, (h.reindex e).mono ?_⟩
  intro y hy
  rw [Finset.mem_map]
  exact ⟨f ⟨y, hy⟩, (u ⟨y, hy⟩).property, he ⟨y, hy⟩⟩

/-- Auxiliary sites protected to the full radius can always be
added without disturbing the designated region. -/
theorem Prioritizes.sum (h : S.Prioritizes X t) (ht : 0 < t) (hh : T.DistGE (2 * t + 1)) :
    (S.directSum T).Prioritizes (X.map Embedding.inl) t := by
  intro v hd hw
  rw [hat_directSum] at hd ⊢
  have he := weight_sumElim (fst v) (snd v)
  rw [sumElim_fst_snd] at he
  refine mem_sumHat.mpr ⟨h _ (fst_mem_dual hd) ?_,
    distGE_iff_symp.mp hh _ (snd_mem_dual hd) (by omega)⟩
  rcases hw with hw | ⟨hw, hx⟩
  · exact .inl (by omega)
  refine .inr ⟨by omega, le_trans ?_ hx⟩
  rw [← card_map (f := (Embedding.inl : ι ↪ ι ⊕ κ)), Finset.map_sdiff]
  apply card_le_card
  apply sdiff_subset_sdiff _ Subset.rfl
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  simpa [fst] using hj

/-- Pad to a prescribed length, with one check per unused site. -/
theorem Prioritizes.pad {S : StabCode (Fin m)} {X : Finset (Fin m)}
    (h : S.Prioritizes X t) (ht : 0 < t) (hn : m ≤ n) :
    ∃ (T : StabCode (Fin n)) (Y : Finset (Fin n)),
      T.rank ≤ S.rank + (n - m) ∧ #Y = #X ∧ T.Prioritizes Y t := by
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n := Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le hn])
  obtain ⟨T, _, hh⟩ := leastRank_attained (n - m) (2 * t + 1)
  refine ⟨_, _, ?_, by rw [card_map, card_map], (h.sum ht hh).reindex e⟩
  rw [rank_reindex, rank, hat_directSum, finrank_sumHat]
  have he := T.rank_add_numLogical
  rw [Fintype.card_fin] at he
  exact Nat.add_le_add_left (show T.rank ≤ n - m by omega) _

end StabCode
