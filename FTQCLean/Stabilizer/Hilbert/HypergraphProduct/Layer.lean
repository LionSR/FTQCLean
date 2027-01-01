/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.BendMasks

/-!
# Classical deficits of the hypergraph product

The leading minimax coefficient is the sum of four classical syndrome
deficits with their active multiplicities, plus the maximum matching
size in the graph of bend ambiguities. No rank assumptions are needed.

This file collects the four oriented families into a single finite
system of tables. Different lines meet in at most one qubit, while
each off-line mask escapes every table.
-/

open Finset Matrix CSSCode Edmonds

namespace HGP

variable {R I S J : Type}
variable [Fintype I] [Fintype J] [Fintype R] [Fintype S]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq S]
variable (H : Matrix R I F2) (K : Matrix S J F2) (t : ℕ)

def rowX : Lines (hgp H K).toStabCode H K (Equiv.refl _) :=
  Lines.ofX _ fun _ h => logicalX_iff.mpr (.inl h)

def colX : Lines (hgp H K).toStabCode Kᵀ Hᵀ (reverseBlocks R I S J) :=
  Lines.ofX _ fun _ h => logicalX_iff.mpr (.inr h)

def colZ : Lines (hgp H K).toStabCode K H (hgpSwapEquiv S J R I) :=
  Lines.ofZ _ fun _ h => logicalZ_iff.mpr (.inl h)

def rowZ : Lines (hgp H K).toStabCode Hᵀ Kᵀ (Equiv.sumComm _ _) :=
  Lines.ofZ _ fun _ h => logicalZ_iff.mpr (.inr h)

/-- A row or column carrying logical words, in either block. -/
abbrev LineIndex := H.activeSites ⊕ Kᵀ.activeSites ⊕ K.activeSites ⊕ Hᵀ.activeSites

def tables : LineIndex H K → (hgp H K).toStabCode.SyndromeTable t :=
  Sum.elim (fun i => ((rowX H K).line i).table t)
    (Sum.elim (fun i => ((colX H K).line i).table t)
      (Sum.elim (fun i => ((colZ H K).line i).table t)
        fun i => ((rowZ H K).line i).table t))

/-- Total classical loss on the product lines. -/
def lineLoss : ℕ :=
  H.activeSites.card * K.syndromeDeficit t + K.activeSites.card * H.syndromeDeficit t +
  Hᵀ.activeSites.card * Kᵀ.syndromeDeficit t + Kᵀ.activeSites.card * Hᵀ.syndromeDeficit t

theorem sum_tables :
    (∑ i, ((tables H K t i).loss : ℝ)) = (lineLoss H K t : ℝ) := by
  simp [Fintype.sum_sum_type, tables, lineLoss]
  ring

theorem offLine_not_subset {X : Finset ((I × J) ⊕ (R × S))} (hx : OffLine X)
    (i : LineIndex H K) : ¬ X ⊆ (tables H K t i).sites := by
  rcases i with i | i | i | i
  · exact grid_refl.not_subset hx (rowX H K) i
  · exact grid_reverse.not_subset hx (colX H K) i
  · exact grid_swap.not_subset hx (colZ H K) i
  · exact grid_exchange.not_subset hx (rowZ H K) i

theorem overlap {i j : LineIndex H K} (hn : i ≠ j) :
    ((tables H K t i).sites ∩ (tables H K t j).sites).card ≤ 1 := by
  refine card_le_one.mpr fun p hp q hq => ?_
  rcases i with i | i | i | i <;> rcases j with j | j | j | j <;>
    simp only [mem_inter, tables, Sum.elim_inl, Sum.elim_inr, Lines.mem_sites] at hp hq
  all_goals
    obtain ⟨⟨a, rfl⟩, ⟨b, he⟩⟩ := hp
    obtain ⟨⟨c, rfl⟩, ⟨d, hf⟩⟩ := hq
    simp only [reverseBlocks, hgpSwapEquiv, Equiv.trans_apply, Equiv.sumComm_apply,
      Equiv.sumCongr_apply, Equiv.refl_apply] at he hf ⊢
    grind

variable {H K t}

theorem handles_or_edge {d : ℕ} (hd : (hgp H K).toStabCode.DistGE d)
    (ht : 2 * t ≤ d + 1) (ht₀ : 2 ≤ t) {X Y : Finset ((I × J) ⊕ (R × S))}
    (hx : X.card ≤ t) (hy : Y.card ≤ t)
    (hu : ¬ (hgp H K).toStabCode.codeSpace.logicalRegions.Avoiding (X ∪ Y)) :
    (∃ i, (tables H K t i).Handles X Y) ∨ s(X, Y) ∈ bendGraph (hgp H K).toStabCode t := by
  have hw : (X ∪ Y).card ≤ d + 1 := (card_union_le ..).trans (by omega)
  have edge : Across X Y t → s(X, Y) ∈ bendGraph (hgp H K).toStabCode t :=
    fun h => mem_bendGraph.mpr ⟨h, hu⟩
  rcases (short_region_iff hd hw).mp hu with (h | h) | (h | h)
  · exact ((rowX H K).handles_or_across grid_refl ht₀ ht hx hy h).imp
      (fun ⟨i, hi⟩ => ⟨.inl i, hi⟩) edge
  · exact ((colX H K).handles_or_across grid_reverse ht₀ ht hx hy h).imp
      (fun ⟨i, hi⟩ => ⟨.inr (.inl i), hi⟩) edge
  · exact ((colZ H K).handles_or_across grid_swap ht₀ ht hx hy h).imp
      (fun ⟨i, hi⟩ => ⟨.inr (.inr (.inl i)), hi⟩) edge
  · exact ((rowZ H K).handles_or_across grid_exchange ht₀ ht hx hy h).imp
      (fun ⟨i, hi⟩ => ⟨.inr (.inr (.inr i)), hi⟩) edge

/-- **Exact leading minimax loss for an arbitrary binary hypergraph product.**
Count one unit for every excess error in each classical syndrome bucket,
plus one per edge of a maximum matching among the remaining ambiguities. -/
theorem leadingRisk_eq {d : ℕ} (hd : (hgp H K).toStabCode.DistGE d)
    (ht : 2 * t ≤ d + 1) (ht₀ : 2 ≤ t) :
    (hgp H K).toStabCode.leadingRisk t =
      (lineLoss H K t : ℝ) + matchingNumber (bendGraph (hgp H K).toStabCode t) := by
  rw [← sum_tables]
  refine StabCode.SyndromeTable.leadingRisk_eq_sum_add_matching hd ht (by omega)
    univ (tables H K t)
    ?_ (bipartite_acrossGraph _ _) ?_ (fun _ _ h => (mem_bendGraph.mp h).2) ?_
  · intro i _ j _ hn
    exact lt_of_le_of_lt (overlap H K t hn) ht₀
  · intro X h
    obtain ⟨hx, ho⟩ := mem_cover_acrossGraph h
    exact ⟨hx, fun i _ => offLine_not_subset H K t ho i⟩
  · intro X Y hx hy hu
    exact (handles_or_edge hd ht ht₀ hx hy hu).imp_left fun ⟨i, hi⟩ => ⟨i, mem_univ _, hi⟩

end HGP
