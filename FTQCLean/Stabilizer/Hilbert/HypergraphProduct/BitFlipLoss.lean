/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.BendProduct
import FTQCLean.Stabilizer.Hilbert.Recovery.SyndromeCriticalLoss
import FTQCLean.Stabilizer.Hilbert.Recovery.IndependentLoss

/-!
# Exact independent single-sector coefficients for arbitrary hypergraph products

There are two kinds of active lines per sector, in disjoint blocks. All
remaining conflicts contribute a product of two classical counts.
No ranks or regularity assumptions on the binary checks are needed.
-/

open Finset Matrix CSSCode Edmonds

namespace HGP

open Pauli

variable {R I S J : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype S]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq S]
  {H : Matrix R I F2} {K : Matrix S J F2} {d t : ℕ}
  {X Y : Finset ((I × J) ⊕ (R × S))}

/-- Total straight-line contribution in the X sector. Swapping the
matrices gives the corresponding contribution in the Z sector. -/
def xLineLoss (H : Matrix R I F2) (K : Matrix S J F2) (t : ℕ) : ℕ :=
  H.activeSites.card * K.syndromeDeficit t + Kᵀ.activeSites.card * Hᵀ.syndromeDeficit t

/-- Independent bit-flip coefficient from the classical checks alone.
Each ordered pair contributes a straight and a single-bend count. -/
noncomputable def xCount (H : Matrix R I F2) (K : Matrix S J F2) (d t : ℕ) :=
  xLineLoss H K t + (bendCount H K d t + bendCount Kᵀ Hᵀ d t)

theorem xCount_bitFlipGraph (hd : (hgp H K).toStabCode.DistGE d)
    (ht : 2 * t ≤ d + 1) (ht₀ : 2 ≤ t) :
    xCount H K d t = xLineLoss H K t + matchingNumber (bitFlipGraph H K d t) := by
  have hx := le_xDistance_iff.mpr (distGE_toStabCode_iff.mp hd).1
  rw [bitFlipGraph, matchingNumber_sectorGraph hx ht ht₀ grid_refl grid_reverse
    (fun _ _ => rfl) (fun _ _ => Sum.inl_ne_inr), card_centers _ _ _ _ grid_refl,
    card_centers _ _ _ _ grid_reverse, xCount]

theorem xCount_phaseFlipGraph (hd : (hgp H K).toStabCode.DistGE d)
    (ht : 2 * t ≤ d + 1) (ht₀ : 2 ≤ t) :
    xCount K H d t = xLineLoss K H t + matchingNumber (phaseFlipGraph H K d t) := by
  have hz := le_zDistance_iff.mpr (distGE_toStabCode_iff.mp hd).2
  rw [zDistance_hgp_eq_xDistance_swap] at hz
  rw [phaseFlipGraph, matchingNumber_sectorGraph hz ht ht₀ grid_swap grid_exchange
    (fun _ _ => rfl) (fun _ _ => Sum.inl_ne_inr), card_centers _ _ _ _ grid_swap,
    card_centers _ _ _ _ grid_exchange, xCount]

section

variable {M N U V : Type} [Fintype M] [Fintype N] [Fintype U] [Fintype V]
  [DecidableEq M] [DecidableEq N] [DecidableEq U] [DecidableEq V]
variable {e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))}
  {f : ((S × R) ⊕ (J × I)) ≃ ((U × V) ⊕ (M × N))}
  {C : StabCode ((U × V) ⊕ (M × N))}
  {P : Finset ((U × V) ⊕ (M × N)) → Pauli ((U × V) ⊕ (M × N))}

private theorem sector_loss (hd : C.DistGE d) (ht : 2 * t ≤ d + 1) (ht₀ : 2 ≤ t)
    (hu : ∀ X, (P X).support = X) (hd' : (d : ℕ∞) ≤ (hgp H K).xDistance)
    (L : Lines C H K e) (L' : Lines C Kᵀ Hᵀ f) (he : GridMap e) (hf : GridMap f)
    (hsep : ∀ i j, e (.inl i) ≠ f (.inl j))
    (hp : ∀ i j, (L.line i).err j = P ((L.line i).err j).support)
    (hp' : ∀ i j, (L'.line i).err j = P ((L'.line i).err j).support)
    (hl : ∀ X Y, C.Conflict P X Y ↔
      Sector H K ((F2.indicator Y - F2.indicator X) ∘ e) ∨
        Sector Kᵀ Hᵀ ((F2.indicator Y - F2.indicator X) ∘ f)) :
    C.CriticalLoss P t (xLineLoss H K t + matchingNumber (sectorGraph H K e f d t)) := by
  let T : H.activeSites ⊕ Kᵀ.activeSites → C.SyndromeTable t :=
    Sum.elim (fun i => ((L.line i).table t)) (fun i => ((L'.line i).table t))
  have hsum : xLineLoss H K t = ∑ i, (T i).loss := by
    simp [xLineLoss, Fintype.sum_sum_type, T]
  rw [hsum]
  have hh : P = (fun X => P (X.map (Function.Embedding.refl _))) := by simp
  rw [hh]
  refine StabCode.SyndromeTable.criticalLoss_of_disjoint (Function.Embedding.refl _)
    hd ht (by omega) hu univ T (by simp) ?_ ?_ (bipartite_acrossGraph _ _) ?_ ?_ ?_
  · rintro (i | i) _ j _
    · exact hp i j
    · exact hp' i j
  · intro i _ j _ hn
    apply Finset.disjoint_left.mpr
    intro p hi hj
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [T, Sum.elim_inl, Sum.elim_inr, Lines.mem_sites] at hi hj
    all_goals
      obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, hh⟩ := hj
    · exact hn (congrArg Sum.inl (Subtype.ext (congrArg Prod.fst
        (Sum.inl.inj (e.injective hh.symm)))))
    · exact hsep _ _ hh.symm
    · exact hsep _ _ hh
    · exact hn (congrArg Sum.inr (Subtype.ext (congrArg Prod.fst
        (Sum.inl.inj (f.injective hh.symm)))))
  · intro A h
    obtain ⟨ha, ho⟩ := mem_cover_acrossGraph h
    refine ⟨ha, by simp, ?_⟩
    rintro (i | i) _
    · exact he.not_subset ho L i
    · exact hf.not_subset ho L' i
  · intro A B h
    rw [hl]
    obtain ⟨ha, hb⟩ := mem_sectorGraph.mp h
    rcases hb with h | h
    · exact .inl (sector_of_split (e := e) (H := H) (K := K) ht ha.1.le ha.2.1.le h)
    · exact .inr (sector_of_split (e := f) (H := Kᵀ) (K := Hᵀ) ht ha.1.le ha.2.1.le h)
  · intro A B _ _ ha hb h
    have hw : (A ∪ B).card ≤ d + 1 := (card_union_le ..).trans (by omega)
    have hm (q) (h : (F2.indicator B - F2.indicator A) q ≠ 0) : q ∈ A ∪ B := by
      by_contra hn
      have h₁ : q ∉ A := fun h => hn (mem_union_left _ h)
      have h₂ : q ∉ B := fun h => hn (mem_union_right _ h)
      exact h (by simp [F2.indicator, h₁, h₂])
    rcases (hl _ _).mp h with h | h
    · rcases (sector_in_iff (e := e) hd' hw).mp ⟨_, h, hm⟩ with h | h
      · obtain ⟨i, hi⟩ := L.explains ha hb h
        exact .inl ⟨.inl i, mem_univ _, .inl hi⟩
      · exact (L.handles_or_across he ht₀ ht ha hb (.inr h)).imp
          (fun ⟨i, hi⟩ => ⟨.inl i, mem_univ _, hi⟩) (fun ha => mem_sectorGraph.mpr ⟨ha, .inl h⟩)
    · rw [xDistance_hgp_transpose] at hd'
      rcases (sector_in_iff (e := f) hd' hw).mp ⟨_, h, hm⟩ with h | h
      · obtain ⟨i, hi⟩ := L'.explains ha hb h
        exact .inl ⟨.inr i, mem_univ _, .inl hi⟩
      · exact (L'.handles_or_across hf ht₀ ht ha hb (.inr h)).imp
          (fun ⟨i, hi⟩ => ⟨.inr i, mem_univ _, hi⟩) (fun ha => mem_sectorGraph.mpr ⟨ha, .inr h⟩)

end

/-- **Exact coefficient for independent X faults.** Compose with
`StabCode.CriticalLoss.iid_bounds` or `StabCode.CriticalLoss.tendsto_iidOptimum`. -/
theorem criticalLoss_bitFlip (hd : (hgp H K).toStabCode.DistGE d) (ht : 2 * t ≤ d + 1)
    (ht₀ : 2 ≤ t) :
    (hgp H K).toStabCode.CriticalLoss bitFlip t (xCount H K d t) := by
  rw [xCount_bitFlipGraph hd ht ht₀]
  refine sector_loss hd ht ht₀ support_bitFlip
    (le_xDistance_iff.mpr (distGE_toStabCode_iff.mp hd).1) (rowX H K) (colX H K)
    grid_refl grid_reverse (fun _ _ => Sum.inl_ne_inr) ?_ ?_ ?_
  · exact fun i j => (bitFlip_support_ofX (hgpLogicalX R S i.val j ∘ (Equiv.refl _).symm)).symm
  · exact fun i j =>
      (bitFlip_support_ofX (hgpLogicalX J I i.val j ∘ (reverseBlocks R I S J).symm)).symm
  · exact fun _ _ => bitFlip_conflict_iff.trans logicalX_iff

/-- **Exact coefficient for independent Z faults.** -/
theorem criticalLoss_phaseFlip (hd : (hgp H K).toStabCode.DistGE d) (ht : 2 * t ≤ d + 1)
    (ht₀ : 2 ≤ t) :
    (hgp H K).toStabCode.CriticalLoss phaseFlip t (xCount K H d t) := by
  rw [xCount_phaseFlipGraph hd ht ht₀]
  have hz := le_zDistance_iff.mpr (distGE_toStabCode_iff.mp hd).2
  rw [zDistance_hgp_eq_xDistance_swap] at hz
  refine sector_loss hd ht ht₀ support_phaseFlip hz (colZ H K) (rowZ H K)
    grid_swap grid_exchange (fun _ _ => Sum.inl_ne_inr) ?_ ?_ ?_
  · exact fun i j =>
      (phaseFlip_support_ofZ (hgpLogicalX S R i.val j ∘ (hgpSwapEquiv S J R I).symm)).symm
  · exact fun i j =>
      (phaseFlip_support_ofZ (hgpLogicalX I J i.val j ∘ (Equiv.sumComm _ _).symm)).symm
  · exact fun _ _ => phaseFlip_conflict_iff.trans logicalZ_iff

end HGP
