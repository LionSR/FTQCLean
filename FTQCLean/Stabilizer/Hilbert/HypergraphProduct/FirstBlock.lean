/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.BitFlipLoss
import FTQCLean.Stabilizer.Hilbert.Surface.LineLoss

/-!
# Faults confined to the first block of a hypergraph product

Without errors in the second block the cycle equation separates into
independent classical row checks. Every logical difference uses a
nonzero row on an active site. This removes every turn contribution,
including when there are weight-two checks.
-/

open Finset Matrix CSSCode Edmonds

namespace HGP

open Pauli

variable {R I S J : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype S]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq S]
  {H : Matrix R I F2} {K : Matrix S J F2} {d t : ℕ}
  {X Y : Finset ((I × J) ⊕ (R × S))}

/-- Exact criterion without any weight restriction. The rows carry
codewords and at least one contraction detects a nonzero one. -/
theorem logicalX_first_iff {A : Matrix I J F2} :
    (hgpBlockWord A (0 : Matrix R S F2) ∈ (hgp H K).C_Z.dual ∧
      hgpBlockWord A (0 : Matrix R S F2) ∉ (hgp H K).C_X) ↔
      (∀ i, K *ᵥ A.row i = 0) ∧ ∃ u, H *ᵥ u = 0 ∧ u ᵥ* A ≠ 0 := by
  have h : A * Kᵀ = Hᵀ * (0 : Matrix R S F2) ↔ ∀ i, K *ᵥ A.row i = 0 := by
    rw [Matrix.mul_zero]
    simp_rw [← vecMul_transpose, ← row_mul_eq_vecMul_row]
    exact ⟨fun hh i => by rw [hh]; rfl, fun hh => Matrix.ext fun i j => congrFun (hh i) j⟩
  rw [hgp, ofCheck_C_Z, ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck,
    hgpHZ_mulVec_blockWord, ← h]
  refine and_congr_right fun hh => ?_
  rw [hgpBlockWord_notMem_iff hh]
  simp

/-- Apply X to exactly the marked locations of the first block. -/
def firstBitFlip (R S : Type) [Fintype R] [Fintype S]
    [DecidableEq R] [DecidableEq S] (X : Finset (I × J)) :
    Pauli ((I × J) ⊕ (R × S)) := bitFlip (X.map Function.Embedding.inl)

private theorem line_of_first_conflict
    (hx : X ⊆ univ.map (Function.Embedding.inl : (I × J) ↪ _))
    (hy : Y ⊆ univ.map (Function.Embedding.inl : (I × J) ↪ _))
    (hc : (hgp H K).toStabCode.Conflict bitFlip X Y) :
    LineIn H K (Equiv.refl _) (X ∪ Y) := by
  let A := Matrix.of fun i j => (F2.indicator Y - F2.indicator X) (.inl (i, j))
  have hv : F2.indicator Y - F2.indicator X = hgpBlockWord A (0 : Matrix R S F2) := by
    funext q
    rcases q with q | q
    · rfl
    have hn : Sum.inr q ∉ univ.map (Function.Embedding.inl : (I × J) ↪ _) := by
      simp [Function.Embedding.inl]
    have hx' : Sum.inr q ∉ X := fun h => hn (hx h)
    have hy' : Sum.inr q ∉ Y := fun h => hn (hy h)
    simp [F2.indicator, hx', hy', hgpBlockWord]
  rw [bitFlip_conflict_iff, hv, logicalX_first_iff] at hc
  obtain ⟨hr, u, hu, hn⟩ := hc
  obtain ⟨i, hi, ha⟩ := exists_row_of_vecMul_ne_zero hn
  refine ⟨i, mem_activeSites.mpr ⟨u, hu, hi⟩, A.row i, hr i, ha, ?_⟩
  intro j hj
  by_contra hm
  have hx' : Sum.inl (i, j) ∉ X := fun h => hm (mem_union_left _ h)
  have hy' : Sum.inl (i, j) ∉ Y := fun h => hm (mem_union_right _ h)
  exact hj (by simp [A, F2.indicator, hx', hy'])

/-- For X faults on the first block only, the syndrome deficit gives
the entire leading term, even at odd distance. -/
theorem criticalLoss_firstBitFlip (hd : (hgp H K).toStabCode.DistGE d)
    (ht : 2 * t ≤ d + 1) (ht₀ : 1 ≤ t) :
    (hgp H K).toStabCode.CriticalLoss (firstBitFlip R S) t
      (H.activeSites.card * K.syndromeDeficit t) := by
  let L := rowX H K
  let T (i : H.activeSites) := (L.line i).table t
  have hsum : H.activeSites.card * K.syndromeDeficit t =
      (∑ i, (T i).loss) + matchingNumber (∅ : Finset (Sym2 (Finset ((I × J) ⊕ (R × S))))) := by
    simp [T, matchingNumber_empty]
  rw [hsum]
  refine StabCode.SyndromeTable.criticalLoss_of_disjoint Function.Embedding.inl hd ht ht₀
    support_bitFlip univ T ?_ ?_ ?_ (side := fun _ => false) (by simp [Bipartite.IsBipartite])
    (by simp [mem_cover]) (by simp) ?_
  · intro i _ q hq
    obtain ⟨j, rfl⟩ := (L.mem_sites i q).mp hq
    exact mem_map_of_mem Function.Embedding.inl (mem_univ (i.val, j))
  · intro i _ j _
    exact (bitFlip_support_ofX (hgpLogicalX R S i.val j ∘ (Equiv.refl _).symm)).symm
  · intro i _ j _ hn
    apply disjoint_left.mpr
    intro q hi hj
    obtain ⟨a, rfl⟩ := (L.mem_sites i q).mp hi
    obtain ⟨b, he⟩ := (L.mem_sites j _).mp hj
    exact hn (Subtype.ext (congrArg Prod.fst (Sum.inl.inj he.symm)))
  · intro X Y hx hy ha hb h
    obtain ⟨i, hi⟩ := L.explains ha hb (line_of_first_conflict hx hy h)
    exact .inl ⟨i, mem_univ _, .inl hi⟩

/-- **Open square with faults on its `(m+1)²` first-block data sites.**
For comparison with Regev et al., arXiv:2605.03054v3, Eq. (4).
The full-data count is `criticalLoss_surfaceCode_bitFlip`. -/
theorem criticalLoss_surfaceCode_firstBitFlip {m t : ℕ} (ht : 2 ≤ t)
    (hd : m + 1 = 2 * t - 1) :
    (surfaceCode m).toStabCode.CriticalLoss (firstBitFlip (Fin m) (Fin m)) t
      ((m + 1) * (2 * t - 1).choose t) := by
  have hx : 2 * t ≤ m + 2 := by omega
  have hn : 2 * t ≤ Fintype.card (Fin (m + 1)) + 1 := by simpa
  have h := criticalLoss_firstBitFlip (t := t) (OpenPatch.distance_layer hx hx)
    (by omega) (by omega)
  rw [OpenPatch.active, card_univ, Fintype.card_fin,
    syndromeDeficit_repetition (ofCheck_openRepCheck_eq_span m) (by omega) hn,
    Fintype.card_fin, ite_eq_left (by omega)] at h
  exact h

end HGP
