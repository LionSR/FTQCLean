/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Locality.LogicalRegions
import FTQCLean.Quantum.Code.Locality.CommutingChecks
import FTQCLean.FT.Counting.Percolation.ComponentInterval
import FTQCLean.FT.Counting.FaultClusters.SharpExponent
import FTQCLean.FT.Counting.Peierls

/-!
# Connected logical regions of commuting-projector codes

Minimal uncorrectable regions induce connected subgraphs in any
graph making each check support a clique. This is the mechanism
of the union lemma (Bravyi, Poulin and Terhal, arXiv:0909.5200,
Lemma 2), applied without a geometric layout or Pauli checks.
-/

open Finset Matrix SimpleGraph

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Q : QCode (∀ i, X i)} {S T : Finset ι}
    {κ : Type*} [Finite κ] {C : κ → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {A : κ → Finset ι} {H : SimpleGraph ι}

/-- **Union lemma.** A check can overlap either region but not both. -/
theorem CheckedBy.detects_union (h : Q.CheckedBy C) (hs : ∀ a, (C a).IsSupportedOn (A a))
    (hd : ∀ a, Disjoint (A a) S ∨ Disjoint (A a) T)
    (hl : Q.Detects (supportedOperators X S)) (hr : Q.Detects (supportedOperators X T)) :
    Q.Detects (supportedOperators X (S ∪ T)) := by
  apply detects_union_iff.mpr
  intro E he F hf
  obtain ⟨x, hx⟩ := mem_detectable_iff_projMatrix.mp (hl he)
  obtain ⟨y, hy⟩ := mem_detectable_iff_projMatrix.mp (hr hf)
  refine mem_detectable_iff_projMatrix.mpr ⟨x * y, ?_⟩
  have hc (a) : Commute (C a) E ∨ Commute (C a) F :=
    (hd a).imp ((hs a).commute_of_disjoint he) ((hs a).commute_of_disjoint hf)
  rw [h.compress_mul E F hc, hx, hy, Matrix.smul_mul, Matrix.mul_smul,
    Submodule.projMatrix_mul_self, smul_smul]

/-- **Connectedness without choosing a logical representative.** -/
theorem CheckedBy.logicalRegion_connected (h : Q.CheckedBy C) (hs : ∀ a, (C a).IsSupportedOn (A a))
    (hh : ∀ a, (A a : Set ι).Pairwise H.Adj) (hm : S ∈ Q.logicalRegions) :
    H.IsConnectedFinset S := by
  obtain ⟨hn, he⟩ := mem_logicalRegions.mp hm
  have hn' : S.Nonempty :=
    card_pos.mp (Nat.le_of_not_lt fun ht => hn (Q.distGE_one S ht))
  obtain ⟨i, hi⟩ := hn'
  let B := H.componentOf S i
  have hb : B ⊆ S := H.componentOf_subset _ _
  have hc : H.IsConnectedFinset B := isConnectedFinset_componentOf hi
  by_cases heq : B = S
  · exact heq ▸ hc
  have hd (a) : Disjoint (A a) B ∨ Disjoint (A a) (S \ B) := by
    by_cases hz : Disjoint (A a) B
    · exact Or.inl hz
    obtain ⟨j, hj, hjb⟩ := not_disjoint_iff.mp hz
    refine Or.inr (disjoint_left.mpr fun k hk hks => ?_)
    obtain ⟨hks, hkn⟩ := mem_sdiff.mp hks
    exact hkn (mem_componentOf_of_adj hjb hks (hh a hj hk (fun e => hkn (e ▸ hjb))))
  have ht := h.detects_union hs hd (he B (Finset.ssubset_iff_subset_ne.mpr ⟨hb, heq⟩))
    (he _ (sdiff_ssubset hb hc.nonempty))
  exact (hn (by rwa [union_sdiff_of_subset hb] at ht)).elim

/-- Sharp half-distance Peierls estimate for the minimal regions.
The counting step is the library estimate for connected sets. -/
theorem CheckedBy.logicalRegions_enumerator_le (h : Q.CheckedBy C)
    (hs : ∀ a, (C a).IsSupportedOn (A a))
    (hh : ∀ a, (A a : Set ι).Pairwise H.Adj) [DecidableRel H.Adj]
    {d Δ : ℕ} (hd : Q.DistGE d) (hd1 : 1 ≤ d)
    (hΔ : ∀ i, #(H.neighborFinset i) ≤ Δ) (hΔ1 : 1 ≤ Δ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹) :
    (BadFamily.halfBad Q.logicalRegions).enumerator (fun _ => p) ≤
      ComposableFT.clusterBound (Fintype.card ι) Δ d p := by
  classical
  have hl : Q.logicalRegions ⊆ H.connectedClustersGE d := by
    intro R hr
    exact mem_connectedClustersGE.mpr
      ⟨le_of_not_gt (fun ht => (mem_logicalRegions.mp hr).1 (hd _ ht)),
        h.logicalRegion_connected hs hh hr⟩
  exact (BadFamily.enumerator_le_of_subset (biUnion_subset_biUnion_of_subset_left _ hl)
    (fun _ => hp0)).trans
      (ComposableFT.enumerator_halfBad_connectedClustersGE_le_ceil H hΔ hΔ1 hd1 hp0 hp)

end QCode
