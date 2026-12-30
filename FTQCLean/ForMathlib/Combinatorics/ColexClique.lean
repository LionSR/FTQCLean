/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
# A sharp upper bound from a shadow cap

Dual use of the Kruskal–Katona theorem (`Finset.kruskal_katona`).
A family of `(r+1)`-sets with at most `choose m r` distinct
`r`-faces has at most `choose m (r+1)` members, for `r ≥ 1`.
In particular, any graph on at most `choose m 2` edges has at
most `choose m 3` triangles, independently of its vertex count.
-/

open scoped FinsetFamily

namespace Finset.Colex

variable {α : Type*} [Fintype α] [LinearOrder α] {m n r : ℕ}

/-- There is a colexicographic initial segment of any feasible
size within a fixed layer. -/
theorem exists_isInitSeg (hm : m ≤ (Fintype.card α).choose r) :
    ∃ B : Finset (Finset α), IsInitSeg B r ∧ #B = m := by
  induction m with
  | zero => exact ⟨∅, isInitSeg_empty, rfl⟩
  | succ m ih =>
    obtain ⟨B, hb, he⟩ := ih (by omega)
    let F := (univ : Finset α).powersetCard r
    have hf : #F = (Fintype.card α).choose r := by simp [F]
    have hn : (F \ B).Nonempty := by
      apply sdiff_nonempty.mpr
      intro h
      have := card_le_card h
      omega
    obtain ⟨U, hu, hmin⟩ := exists_min_image _ toColex hn
    obtain ⟨hu, hnu⟩ := mem_sdiff.mp hu
    have hw := (mem_powersetCard.mp hu).2
    refine ⟨insert U B, ⟨?_, ?_⟩, by rw [card_insert_of_notMem hnu, he]⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl | h
      · exact hw
      exact hb.1 h
    intro s t hs ht
    apply mem_insert_of_mem
    rcases mem_insert.mp hs with rfl | h
    · by_contra hh
      exact ht.1.not_ge (hmin t (mem_sdiff.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _, ht.2⟩, hh⟩))
    exact hb.2 h ht

omit [Fintype α] in
theorem IsInitSeg.subset_of_card_le {A B : Finset (Finset α)} (ha : IsInitSeg A r)
    (hb : IsInitSeg B r) (he : #A ≤ #B) : A ⊆ B := by
  rcases ha.total hb with h | h
  · exact h
  exact (eq_of_subset_of_card_le h he).ge

theorem isInitSeg_layer {X : Finset (Fin n)} (hx : ∀ i, i ∈ X ↔ i.val < m) (r : ℕ) :
    IsInitSeg (X.powersetCard r) r := by
  refine ⟨Set.sized_powersetCard _ _, ?_⟩
  intro U V hu h
  refine mem_powersetCard.mpr ⟨?_, h.2⟩
  intro i hi
  by_cases hit : i ∈ U
  · exact (mem_powersetCard.mp hu).1 hit
  obtain ⟨j, hj, _, he⟩ := toColex_le_toColex.mp h.1.le hi hit
  exact (hx i).mpr (lt_of_le_of_lt he ((hx j).mp ((mem_powersetCard.mp hu).1 hj)))

end Finset.Colex

namespace Finset

open Finset.Colex

variable {m n r : ℕ} {A : Finset (Finset (Fin n))}

/-- Compress a family, keeping its size and fitting its shadow
inside any sufficiently large colexicographic initial segment. -/
theorem compress_shadow {B : Finset (Finset (Fin n))}
    (ha : (A : Set (Finset (Fin n))).Sized (r + 1))
    (hb : IsInitSeg B r) (he : #(∂ A) ≤ #B) :
    ∃ C : Finset (Finset (Fin n)), IsInitSeg C (r + 1) ∧ #C = #A ∧ ∂ C ⊆ B := by
  have hi : A ⊆ (univ : Finset (Fin n)).powersetCard (r + 1) :=
    fun _ hu => mem_powersetCard.mpr ⟨subset_univ _, ha hu⟩
  have ht := card_le_card hi
  rw [card_powersetCard, card_univ] at ht
  obtain ⟨C, hc, hr⟩ := exists_isInitSeg ht
  exact ⟨C, hc, hr, hc.shadow.subset_of_card_le hb ((kruskal_katona ha hr.le hc).trans he)⟩

/-- Integer clique form of Kruskal–Katona, including equality
at the binomial threshold. -/
theorem card_le_choose_of_shadow_le (hr : 0 < r)
    (ha : (A : Set (Finset (Fin n))).Sized (r + 1)) (hh : #(∂ A) ≤ m.choose r) :
    #A ≤ m.choose (r + 1) := by
  rcases le_total n m with hm | hm
  · have hi : A ⊆ (univ : Finset (Fin n)).powersetCard (r + 1) :=
      fun _ hu => mem_powersetCard.mpr ⟨subset_univ _, ha hu⟩
    simpa using (card_le_card hi).trans
      ((card_powersetCard _ _).le.trans (Nat.choose_le_choose _ (by simpa)))
  let X : Finset (Fin n) := attachFin (range m) (fun _ h => (mem_range.mp h).trans_le hm)
  have hx : ∀ i, i ∈ X ↔ i.val < m := by simp [X]
  have hc : #X = m := by simp [X]
  obtain ⟨C, hi, he, hs⟩ := compress_shadow ha (isInitSeg_layer hx r) (by
    rw [card_powersetCard, hc]; exact hh)
  have ht : C ⊆ X.powersetCard (r + 1) := by
    intro U hu
    have hw : #U = r + 1 := hi.1 hu
    refine mem_powersetCard.mpr ⟨?_, hw⟩
    intro i h
    obtain ⟨V, hv, hV, h'⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr h)
      (show #({i} : Finset (Fin n)) ≤ r by simpa) (by omega)
    have : V ∈ ∂ C := mem_shadow_iff_exists_mem_card_add_one.mpr ⟨U, hu, hV, by omega⟩
    exact (mem_powersetCard.mp (hs this)).1 (singleton_subset_iff.mp hv)
  simpa only [he, card_powersetCard, hc] using card_le_card ht

end Finset
