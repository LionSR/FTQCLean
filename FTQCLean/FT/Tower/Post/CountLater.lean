/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Unencode.TruncExRec

/-!
# The fault count of a good exRec against any later bad set

`Gadgets.count_le` bounds the faults counted in a good truncated exRec of `L` (those of its
leading error corrections, its gate fragment, and its trailing error corrections followed by a
good location) by the faults of its exRec outside the exRecs of the later bad locations. The
argument uses the bad set only through two properties of the set `D` of later bad locations
removed from the exRec of `L`: every member of `D` comes after `L` and is bad. This file states
the count for any such `D` (`Gadgets.count_le_of_later`), so that the bound may come from a
truncation computed on another set of locations, such as copies of the locations of `C`.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §§3–5 and §9 (truncated exRecs);
Gottesman, *Surviving as a Quantum Computer in a Classical World*, Procedure 14.1.

## Main statements

* `FTQCLean.Tower.Gadgets.count_le_of_later`: the count of a good exRec, from a bound on the
  faults of its exRec outside the exRecs of later bad locations.
-/

open Finset

namespace FTQCLean.Tower

namespace Gadgets

variable {G : Gadgets} {Out : Type} {C : Circ Out}

open Classical in
/-- **The fault count of a good exRec against any later bad set** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §9; Gottesman, Procedure 14.1): if every location of `D` comes after `L` and
lies in `Bad`, and the faults of `F₁` in the exRec of `L` outside the exRecs of `D` number at
most `t`, then the faults of its leading error corrections, of its gate fragment and of its
trailing error corrections whose next location is outside `Bad` number at most `t`. -/
theorem count_le_of_later (F₁ : G.EncLoc C → Symp (G.EncQ C) F2) {Φ : Finset (G.EncLoc C)}
    (hΦ : ∀ x ∉ Φ, F₁ x = 0) {t : ℕ} {Bad D : Finset C.Loc} {L : C.Loc} {B : List C.Loc}
    (hB : C.frag.order = C.frag.pre L ++ L :: B) (hDB : ∀ L' ∈ D, L' ∈ B ∧ L' ∈ Bad)
    (hD : #(Φ ∩ (G.exRec C L \ D.biUnion (G.exRec C))) ≤ t) :
    ∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i)) + cnt F₁ (gateSet L) +
      ∑ j ∈ univ.filter (NextGood Bad L), cnt F₁ (G.ecOn C L (ecQ L j)) ≤ t := by
  have hnd : (C.frag.pre L ++ L :: B).Nodup := hB ▸ C.frag.nodup
  have hLB : L ∉ B := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  have hAB : ∀ x ∈ C.frag.pre L, x ∉ B := fun x hx hxB =>
    (List.nodup_append.1 hnd).2.2 _ hx _ (List.mem_cons_of_mem _ hxB) rfl
  -- the three parts
  set S₁ := univ.biUnion fun i => (G.lead C L ((C.frag.op L).qubit i)).filter (F₁ · ≠ 0)
  set S₂ := (gateSet (G := G) L).filter (F₁ · ≠ 0)
  set S₃ := (univ.filter (NextGood Bad L)).biUnion
    fun j => (G.ecOn C L (ecQ L j)).filter (F₁ · ≠ 0)
  have h₁ : ∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i)) = #S₁ := by
    rw [card_biUnion]
    · rfl
    intro i _ i' _ hii'
    refine disjoint_left.2 fun x hx hx' => hii' ?_
    obtain ⟨L₀, -, hx⟩ := mem_lead.1 (mem_filter.1 hx).1
    obtain ⟨L₀', -, hx'⟩ := mem_lead.1 (mem_filter.1 hx').1
    exact (C.frag.op L).qubit.injective (block_eq_of_mem_ecOn hx hx').2
  have h₃ : ∑ j ∈ univ.filter (NextGood Bad L), cnt F₁ (G.ecOn C L (ecQ L j)) = #S₃ := by
    rw [card_biUnion]
    · rfl
    intro j _ j' _ hjj'
    refine disjoint_left.2 fun x hx hx' => hjj' ?_
    exact Fin.castLE_injective _ ((C.frag.op L).qubit.injective
      (block_eq_of_mem_ecOn (mem_filter.1 hx).1 (mem_filter.1 hx').1).2)
  have hfst₁ : ∀ x ∈ S₁, x.1 ∈ C.frag.pre L := by
    intro x hx
    obtain ⟨i, -, hx⟩ := mem_biUnion.1 hx
    obtain ⟨L₀, hL₀, hx⟩ := mem_lead.1 (mem_filter.1 hx).1
    rw [fst_of_mem_ecOn hx]
    exact (C.frag.prev_eq_some hL₀).1
  have hS₂ : ∀ x ∈ S₂, x.1 = L ∧ ¬x.2.isRight := by
    intro x hx
    obtain ⟨g, -, rfl⟩ := mem_image.1 (mem_filter.1 hx).1
    exact ⟨rfl, by simp⟩
  have hS₃ : ∀ x ∈ S₃, ∃ j, NextGood Bad L j ∧ x ∈ G.ecOn C L (ecQ L j) := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := mem_biUnion.1 hx
    exact ⟨j, (mem_filter.1 hj).2, (mem_filter.1 hx).1⟩
  have hd₁₂ : Disjoint S₁ S₂ := disjoint_left.2 fun x hx hx' =>
    C.frag.not_mem_pre L ((hS₂ x hx').1 ▸ hfst₁ x hx)
  have hd₁₃ : Disjoint S₁ S₃ := disjoint_left.2 fun x hx hx' => by
    obtain ⟨j, -, hj⟩ := hS₃ x hx'
    exact C.frag.not_mem_pre L (fst_of_mem_ecOn hj ▸ hfst₁ x hx)
  have hd₂₃ : Disjoint S₂ S₃ := disjoint_left.2 fun x hx hx' => by
    obtain ⟨j, -, hj⟩ := hS₃ x hx'
    exact (hS₂ x hx).2 (isRight_of_mem_ecOn hj)
  -- the parts lie in the truncated exRec
  have hsub : S₁ ∪ S₂ ∪ S₃ ⊆ Φ ∩ (G.exRec C L \ D.biUnion (G.exRec C)) := by
    intro x hx
    have hF : F₁ x ≠ 0 := by
      rcases mem_union.1 hx with hx | hx
      · rcases mem_union.1 hx with hx | hx
        · obtain ⟨i, -, hx⟩ := mem_biUnion.1 hx; exact (mem_filter.1 hx).2
        · exact (mem_filter.1 hx).2
      · obtain ⟨j, -, hx⟩ := mem_biUnion.1 hx; exact (mem_filter.1 hx).2
    refine mem_inter.2 ⟨by_contra fun h => hF (hΦ x h), mem_sdiff.2 ⟨?_, fun hm => ?_⟩⟩
    · rcases mem_union.1 hx with hx | hx
      · rcases mem_union.1 hx with hx | hx
        · obtain ⟨i, -, hx⟩ := mem_biUnion.1 hx
          exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, (mem_filter.1 hx).1⟩)
        · obtain ⟨g, -, rfl⟩ := mem_image.1 (mem_filter.1 hx).1
          exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
      · obtain ⟨j, -, hj⟩ := hS₃ x hx
        obtain ⟨p, -, rfl⟩ := mem_ecOn.1 hj
        exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    · obtain ⟨L', hL', hx'⟩ := mem_biUnion.1 hm
      obtain ⟨hL'B, hL'Bad⟩ := hDB L' hL'
      have hLL' : L ≠ L' := fun h => hLB (h ▸ hL'B)
      rcases mem_union.1 hx' with hx' | hx'
      · -- `x` is in the rectangle of `L'`
        obtain ⟨r, -, rfl⟩ := mem_image.1 hx'
        rcases mem_union.1 hx with hx | hx
        · rcases mem_union.1 hx with hx | hx
          · exact hAB _ (hfst₁ _ hx) hL'B
          · exact hLL' (hS₂ _ hx).1.symm
        · obtain ⟨j, -, hj⟩ := hS₃ _ hx
          exact hLL' (fst_of_mem_ecOn hj).symm
      · -- `x` is in a leading error correction of `L'`
        obtain ⟨i', -, hx'⟩ := mem_biUnion.1 hx'
        obtain ⟨L₀', hL₀', hx'⟩ := mem_lead.1 hx'
        have hq' : (C.frag.op L').qubit i' ∈ (C.frag.op L').support :=
          mem_map_of_mem _ (mem_univ _)
        rcases mem_union.1 hx with hx | hx
        · rcases mem_union.1 hx with hx | hx
          · obtain ⟨i, -, hx⟩ := mem_biUnion.1 hx
            obtain ⟨L₀, hL₀, hx⟩ := mem_lead.1 (mem_filter.1 hx).1
            obtain ⟨rfl, hqq⟩ := block_eq_of_mem_ecOn hx hx'
            rw [← hqq] at hL₀' hq'
            exact hLL' (C.frag.prev_inj (mem_map_of_mem _ (mem_univ _)) hq' hL₀ hL₀')
          · exact (hS₂ x hx).2 (isRight_of_mem_ecOn hx')
        · obtain ⟨j, ⟨L'', hL'', hq'', hp''⟩, hj⟩ := hS₃ x hx
          obtain ⟨rfl, hqq⟩ := block_eq_of_mem_ecOn hj hx'
          rw [← hqq] at hL₀' hq'
          exact hL'' (C.frag.prev_inj hq'' hq' hp'' hL₀' ▸ hL'Bad)
  calc ∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i)) + cnt F₁ (gateSet L) +
        ∑ j ∈ univ.filter (NextGood Bad L), cnt F₁ (G.ecOn C L (ecQ L j))
      = #(S₁ ∪ S₂ ∪ S₃) := by
        rw [h₁, h₃, card_union_of_disjoint (disjoint_union_left.2 ⟨hd₁₃, hd₂₃⟩),
          card_union_of_disjoint hd₁₂]
        rfl
    _ ≤ t := (card_le_card hsub).trans hD

end Gadgets

end FTQCLean.Tower
