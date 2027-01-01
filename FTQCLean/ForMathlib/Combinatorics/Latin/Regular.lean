/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Latin.PartialRectangle

/-!
# Regular fillings and counting rows and columns

König's theorem on a regular bipartite graph gives a partial
Latin rectangle in which every row and column sees every symbol.
-/

open Finset

namespace BipartiteEdgeColoring

variable {L R : Type*} [DecidableEq L] [DecidableEq R]

theorem degL_count [Fintype R] (P : Finset (L × R)) (x : L) :
    degL P x = #(univ.filter fun y => (x, y) ∈ P) := by
  refine card_bij (fun e _ => e.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ he
    obtain ⟨hh, rfl⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _, hh⟩
  · intro e he f hf h
    exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) h
  intro y hy
  exact ⟨(x, y), mem_filter.mpr ⟨(mem_filter.mp hy).2, rfl⟩, rfl⟩

theorem degR_count [Fintype L] (P : Finset (L × R)) (y : R) :
    degR P y = #(univ.filter fun x => (x, y) ∈ P) := by
  refine card_bij (fun e _ => e.1) ?_ ?_ ?_
  · rintro ⟨a, b⟩ he
    obtain ⟨hh, rfl⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _, hh⟩
  · intro e he f hf h
    exact Prod.ext h ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)
  intro x hx
  exact ⟨(x, y), mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩, rfl⟩

private theorem unique_color {E : Type*} (P : Finset E) (c : E → ℕ) {n : ℕ}
    (hn : #P = n) (hc : ∀ e ∈ P, c e < n)
    (hi : ∀ e ∈ P, ∀ f ∈ P, c e = c f → e = f) (z : Fin n) :
    #(P.filter fun e => c e = z.val) = 1 := by
  classical
  let g : ↥P → Fin n := fun e => ⟨c e, hc _ e.property⟩
  have hh : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card g).mpr
    exact ⟨fun e f h => Subtype.ext (hi _ e.property _ f.property (congrArg Fin.val h)),
      by rw [Fintype.card_coe, Fintype.card_fin, hn]⟩
  obtain ⟨e, he⟩ := hh.2 z
  have hz : c e.val = z.val := congrArg Fin.val he
  refine card_eq_one.mpr ⟨e.val, ?_⟩
  ext x
  rw [mem_filter, mem_singleton]
  exact ⟨fun h => hi x h.1 _ e.property (h.2.trans hz.symm), by
    rintro rfl
    exact ⟨e.property, hz⟩⟩

namespace PartialLatin

variable [Finite L] [Finite R]

/-- Every regular set of cells admits a filling with no omitted
symbols, including the empty alphabet at degree zero. -/
theorem regular (C : Type*) [Fintype C] (P : Finset (L × R))
    (hl : ∀ x, degL P x = Fintype.card C) (hr : ∀ y, degR P y = Fintype.card C) :
    Nonempty (PartialLatin P (fun _ : C => ∅) (fun _ : C => ∅)) := by
  classical
  obtain ⟨c, hc, hi⟩ := exists_proper_of_regular Prod.fst Prod.snd _ P hl hr
  let u := Fintype.equivFin C
  refine ⟨fun z => P.filter (fun e => c e = (u z).val), ?_, ?_, ?_, ?_⟩
  · intro e
    constructor
    · intro he
      obtain ⟨z, hz⟩ := u.surjective ⟨c e, hc e he⟩
      exact ⟨z, mem_filter.mpr ⟨he, (congrArg Fin.val hz).symm⟩⟩
    rintro ⟨z, hz⟩
    exact (mem_filter.mp hz).1
  · intro e z z' he he'
    exact u.injective (Fin.ext ((mem_filter.mp he).2.symm.trans (mem_filter.mp he').2))
  · intro z x
    simp only [notMem_empty, ↓reduceIte, add_zero, degL, filter_filter]
    rw [filter_congr (fun e _ => and_comm)]
    rw [← filter_filter]
    refine unique_color _ c (hl x) (fun e he => hc _ (mem_filter.mp he).1) ?_ _
    intro e he f hf hh
    exact by_contra fun h => hi _ (mem_filter.mp he).1 _ (mem_filter.mp hf).1 h
      (Or.inl ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)) hh
  intro z y
  simp only [notMem_empty, ↓reduceIte, add_zero, degR, filter_filter]
  rw [filter_congr (fun e _ => and_comm)]
  rw [← filter_filter]
  refine unique_color _ c (hr y) (fun e he => hc _ (mem_filter.mp he).1) ?_ _
  intro e he f hf hh
  exact by_contra fun h => hi _ (mem_filter.mp he).1 _ (mem_filter.mp hf).1 h
    (Or.inr ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm)) hh

end PartialLatin

end BipartiteEdgeColoring
