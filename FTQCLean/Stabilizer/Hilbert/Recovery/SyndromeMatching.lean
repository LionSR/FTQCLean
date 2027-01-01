/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Recovery.SyndromeTable
import FTQCLean.Binary.Matching.BipartiteVertexCover

/-!
# Exact leading loss from classical tables and bipartite matching

After the table entries are accounted for, remaining ambiguities may
give a bipartite graph on unused size-`t` masks. A matching charges
disjoint pairs in the dual. A vertex cover extends the list of masks
excluded by minimum-weight table representatives. König's theorem
makes the bounds agree.
-/

open Finset Edmonds

namespace StabCode.SyndromeTable

variable {ι : Type} [Fintype ι] {S : StabCode ι} {t d : ℕ}

/-- A strictly lighter rival forces the exclusion of this mask. -/
def Forces (A : S.SyndromeTable t) (X : Finset ι) : Prop :=
  ∃ Y : Finset ι, Y.card < t ∧ A.Explains X Y

/-- The table handles this ambiguity, possibly by forcing one endpoint
through a third mask. -/
def Handles (A : S.SyndromeTable t) (X Y : Finset ι) : Prop :=
  A.Explains X Y ∨ A.Forces X ∨ A.Forces Y

variable [DecidableEq ι] {K : Type*}
variable (s : Finset K) (T : K → S.SyndromeTable t)
variable {E : Finset (Sym2 (Finset ι))} {side : Finset ι → Bool}

/-- A set of discarded masks for the union of the table and edge conflicts. -/
theorem blocks_add_matching (hd : S.DistGE d) (ht : 2 * t ≤ d + 1)
    (hb : Bipartite.IsBipartite E side) (hv : ∀ X ∈ cover E, X.card = t) :
    ∃ F : Finset (Finset ι), F.card ≤ (∑ i ∈ s, (T i).loss) + matchingNumber E ∧
      (∀ X ∈ F, X.card = t) ∧ ∀ X Y : Finset ι, X.card ≤ t → Y.card ≤ t →
      ((∃ i ∈ s, (T i).Handles X Y) ∨ s(X, Y) ∈ E) → X ∈ F ∨ Y ∈ F := by
  classical
  obtain ⟨C, hC, hN, hF⟩ := hb.exists_cover
  choose F hf hs ha using fun i => (T i).blocks hd ht
  have force (i : K) (X : Finset ι) (hx : X.card ≤ t) (h : (T i).Forces X) : X ∈ F i := by
    obtain ⟨Y, hy, h⟩ := h
    exact (ha i _ _ hx hy.le h).resolve_right fun h' => hy.ne (hs i _ h')
  refine ⟨s.biUnion F ∪ C, ?_, ?_, ?_⟩
  · have hF' : (s.biUnion F).card ≤ ∑ i ∈ s, (T i).loss :=
      card_biUnion_le.trans_eq (sum_congr rfl fun i _ => hf i)
    exact (card_union_le _ _).trans (Nat.add_le_add hF' hN.le)
  · intro X hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      exact hs i _ hi
    · exact hv X (hC h)
  · intro X Y hx hy hu
    rcases hu with ⟨i, hi, h⟩ | h
    · have hf' : X ∈ F i ∨ Y ∈ F i := by
        rcases h with h | h | h
        · exact ha i _ _ hx hy h
        · exact .inl (force _ _ hx h)
        · exact .inr (force _ _ hy h)
      exact hf'.imp (fun h => mem_union_left _ (mem_biUnion.mpr ⟨i, hi, h⟩))
        (fun h => mem_union_left _ (mem_biUnion.mpr ⟨i, hi, h⟩))
    · exact (hF _ _ h).imp (mem_union_right _) (mem_union_right _)

/-- A lower bound that works with either all nonempty masks up to size
`t` or just the critical layer. -/
theorem sum_add_matching_le (D : Finset (Finset ι)) {k : ℕ} (hk : ∀ X ∈ D, k ≤ X.card)
    (ho : (s : Set K).Pairwise fun i j => ((T i).sites ∩ (T j).sites).card < k)
    (hb : Bipartite.IsBipartite E side)
    (hv : ∀ X ∈ cover E, X ∈ D ∧ ∀ i ∈ s, ¬ X ⊆ (T i).sites)
    (z : Finset ι → ℝ) (hz : ∀ X, 0 ≤ z X)
    (hl : ∀ i ∈ s, ((T i).loss : ℝ) ≤ ∑ X ∈ D with X ⊆ (T i).sites, z X)
    (hp : ∀ X Y, s(X, Y) ∈ E → 1 ≤ z X + z Y) :
    (∑ i ∈ s, ((T i).loss : ℝ)) + matchingNumber E ≤ ∑ X ∈ D, z X := by
  classical
  let B := fun i => D.filter (fun X => X ⊆ (T i).sites)
  have hh : (s : Set K).PairwiseDisjoint B := by
    intro i hi j hj hn
    apply Finset.disjoint_left.mpr
    intro X hX hY
    obtain ⟨hx, hs⟩ := mem_filter.mp hX
    exact (ho hi hj hn).not_ge ((hk X hx).trans (card_le_card
      (subset_inter hs (mem_filter.mp hY).2)))
  have hdisj : Disjoint (s.biUnion B) (cover E) := by
    refine Finset.disjoint_left.mpr fun X hx hy => ?_
    obtain ⟨i, hi, h⟩ := mem_biUnion.mp hx
    exact (hv X hy).2 i hi (mem_filter.mp h).2
  refine (add_le_add (sum_le_sum hl) (matchingNumber_le_sum hb.loopless z hz hp)).trans ?_
  rw [← sum_biUnion hh, ← sum_union hdisj]
  exact sum_le_sum_of_subset_of_nonneg
    (union_subset (biUnion_subset.mpr fun _ _ => filter_subset ..) (fun X h => (hv X h).1))
    (fun X _ _ => hz X)

/-- **Classical deficits plus a matching number.** Table regions may
overlap on fewer than `t` qubits. The extra edges join size-`t` masks
outside the tables and are genuine logical ambiguities. All ambiguities
must be handled by a table or be among these edges. -/
theorem leadingRisk_eq_sum_add_matching (hd : S.DistGE d) (ht : 2 * t ≤ d + 1)
    (ht₀ : 0 < t) (s : Finset K) (T : K → S.SyndromeTable t)
    (ho : (s : Set K).Pairwise fun i j => ((T i).sites ∩ (T j).sites).card < t)
    {E : Finset (Sym2 (Finset ι))} {side : Finset ι → Bool}
    (hb : Bipartite.IsBipartite E side)
    (hv : ∀ X ∈ cover E, X.card = t ∧ ∀ i ∈ s, ¬ X ⊆ (T i).sites)
    (he : ∀ X Y, s(X, Y) ∈ E → ¬ S.codeSpace.logicalRegions.Avoiding (X ∪ Y))
    (hc : ∀ X Y : Finset ι, X.card ≤ t → Y.card ≤ t →
      ¬ S.codeSpace.logicalRegions.Avoiding (X ∪ Y) →
      (∃ i ∈ s, (T i).Handles X Y) ∨ s(X, Y) ∈ E) :
    S.leadingRisk t = (∑ i ∈ s, ((T i).loss : ℝ)) + matchingNumber E := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨F, hc', hf, hp⟩ := blocks_add_matching s T hd ht hb (fun X h => (hv X h).1)
    refine (leadingRisk_le_of_blocks hd ht F hf ?_).trans ?_
    · exact fun X Y hx hy h => hp X Y hx hy (hc _ _ hx hy h)
    · exact_mod_cast hc'
  · obtain ⟨z, hz, htotal⟩ := (leadingRisk_le_iff hd ht).mp le_rfl
    refine le_trans (sum_add_matching_le s T _ (k := t) ?_ ho hb ?_ z hz.nonneg ?_ ?_) htotal
    · exact fun X hx => (mem_powersetCard.mp hx).2.ge
    · exact fun X hx => ⟨mem_powersetCard.mpr ⟨subset_univ _, (hv _ hx).1⟩, (hv X hx).2⟩
    · intro i _
      refine (T i).paid _ (hz.toErrorPrices ht₀) _ hz.nonneg ?_
      intro a _
      simp [FinitePacking.layerCap]
    · intro X Y h
      have hx := (hv X (mem_cover.mpr ⟨_, h, by simp⟩)).1
      have hy := (hv Y (mem_cover.mpr ⟨_, h, by simp⟩)).1
      simpa [FinitePacking.layerCap, hx, hy] using hz.split hx.le hy.le (he _ _ h)

end StabCode.SyndromeTable
