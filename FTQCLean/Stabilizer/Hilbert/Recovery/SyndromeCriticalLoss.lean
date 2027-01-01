/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.SyndromeMatching
import FTQCLean.Stabilizer.Hilbert.Recovery.CriticalLoss

/-!
# Critical loss from disjoint tables and a residual matching

Unlike the unrestricted-mask formula, this argument charges also
the nonempty masks of size smaller than `t`. Disjoint regions avoid
charging a mask twice. This yields the sharp coefficient for a
specified Pauli at each mask.
-/

open Finset Edmonds

namespace StabCode.SyndromeTable

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t d : ℕ}
  {U : Finset ι → Pauli ι} {K : Type*}
  {E : Finset (Sym2 (Finset ι))} {side : Finset ι → Bool}

/-- Faults may be restricted to a chosen subset of the physical
locations. This preserves the number of trials in the noise law. -/
theorem criticalLoss_of_disjoint {κ : Type} [Fintype κ] (e : κ ↪ ι)
    (hd : S.DistGE d) (ht : 2 * t ≤ d + 1) (ht₀ : 0 < t)
    (hu : ∀ X, (U X).support = X) (s : Finset K) (T : K → S.SyndromeTable t)
    (hs : ∀ i ∈ s, (T i).sites ⊆ univ.map e)
    (hp : ∀ i ∈ s, ∀ j ∈ (T i).labels, (T i).err j = U ((T i).err j).support)
    (ho : (s : Set K).PairwiseDisjoint (fun i => (T i).sites))
    (hb : Bipartite.IsBipartite E side)
    (hv : ∀ X ∈ cover E, X.card = t ∧ X ⊆ univ.map e ∧ ∀ i ∈ s, ¬ X ⊆ (T i).sites)
    (he : ∀ X Y, s(X, Y) ∈ E → S.Conflict U X Y)
    (hc : ∀ X Y : Finset ι, X ⊆ univ.map e → Y ⊆ univ.map e →
      X.card ≤ t → Y.card ≤ t → S.Conflict U X Y →
      (∃ i ∈ s, (T i).Handles X Y) ∨ s(X, Y) ∈ E) :
    S.CriticalLoss (fun X => U (X.map e)) t ((∑ i ∈ s, (T i).loss) + matchingNumber E) := by
  classical
  constructor
  · intro w hw
    let D := (univ.map e).powerset.filter (fun X : Finset ι => 1 ≤ X.card ∧ X.card ≤ t)
    have hk (X) (h : X ∈ D) := (mem_filter.mp h).2.1
    have hi (X) (h : X ∈ cover E) : X ∈ D := by
      exact mem_filter.mpr ⟨mem_powerset.mpr (hv X h).2.1, (hv X h).1.symm ▸ ht₀, (hv X h).1.le⟩
    rw [Nat.cast_add, Nat.cast_sum]
    refine (sum_add_matching_le s T D hk ?_ hb (fun X h => ⟨hi X h, (hv X h).2.2⟩)
      (fun X => w (U X)) (fun X => hw.nonneg _) ?_ ?_).trans ?_
    · intro i hi j hj hn
      rw [disjoint_iff_inter_eq_empty.mp (ho hi hj hn), card_empty]
      exact Nat.zero_lt_one
    · intro i hi
      refine (T i).paid D hw _ (fun _ => hw.nonneg _) ?_
      intro j hj
      rcases eq_or_ne ((T i).err j).support ∅ with h | h
      · rw [hw.empty _ h]
        exact ite_nonneg (hw.nonneg _) le_rfl
      have hD : ((T i).err j).support ∈ D := mem_filter.mpr
        ⟨mem_powerset.mpr (((T i).inside j hj).trans (hs i hi)),
          card_pos.mpr (ne_empty_iff_nonempty.mp h), (T i).size _ hj⟩
      rw [ite_eq_left hD, ← hp i hi j hj]
    · intro X Y h
      refine hw.pair ?_ ?_ (he _ _ h).1 (he _ _ h).2
      · rw [hu]
        exact (hv X (mem_cover.mpr ⟨_, h, by simp⟩)).1.le
      · rw [hu]
        exact (hv Y (mem_cover.mpr ⟨_, h, by simp⟩)).1.le
    · let m : Finset κ ↪ Finset ι := ⟨Finset.map e, Finset.map_injective e⟩
      change _ ≤ ∑ X : Finset κ with X.card ≤ t, w (U (m X))
      rw [← sum_map _ m (fun X => w (U X))]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hw.nonneg _)
      intro X h
      obtain ⟨ha, _, hb⟩ := mem_filter.mp h
      obtain ⟨Y, _, rfl⟩ := subset_map_iff.mp (mem_powerset.mp ha)
      exact Finset.mem_map.mpr ⟨Y, mem_filter.mpr ⟨mem_univ _, by rwa [card_map] at hb⟩, rfl⟩
  · obtain ⟨F, hF, hsize, h⟩ := blocks_add_matching s T hd ht hb fun X h => (hv X h).1
    refine ⟨F.preimage (Finset.map e) (Finset.map_injective e).injOn, ?_, ?_, ?_⟩
    · rw [card_preimage]
      exact (card_filter_le _ _).trans hF
    · intro X hx
      simpa only [card_map] using hsize _ (mem_preimage.mp hx)
    · intro X Y hx hy hh
      have hX := (Finset.map_subset_map (f := e)).mpr (subset_univ X)
      have hY := (Finset.map_subset_map (f := e)).mpr (subset_univ Y)
      have h₁ : (X.map e).card ≤ t := by rwa [card_map]
      have h₂ : (Y.map e).card ≤ t := by rwa [card_map]
      rw [mem_preimage, mem_preimage]
      exact h _ _ h₁ h₂ (hc _ _ hX hY h₁ h₂ hh)

end StabCode.SyndromeTable
