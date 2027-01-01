/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.Bipartite

/-!
# Integral bipartite vertex cover from Egerváry's certificate

König's matching theorem in the edge-set interface of `Edmonds`.
Round the dual for the constant weight one. On one side take all
positive weights, on the other all weights of at least one. Every
matched edge contributes exactly one chosen vertex by tightness.
We also record the weak inequality for arbitrary nonnegative costs.
-/

open Finset

namespace Edmonds

variable {V : Type*} {E M : Finset (Sym2 V)}

open scoped Classical in
/-- Maximum number of disjoint edges. -/
noncomputable def matchingNumber (E : Finset (Sym2 V)) : ℕ :=
  (E.powerset.filter (IsMatching E)).sup Finset.card

theorem IsMatching.card_le (h : IsMatching E M) : M.card ≤ matchingNumber E := by
  classical
  exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr h.subset, h⟩)

theorem exists_max_card (E : Finset (Sym2 V)) :
    ∃ M, IsMatching E M ∧ matchingNumber E = M.card := by
  classical
  obtain ⟨M, hM, he⟩ := exists_mem_eq_sup (E.powerset.filter (IsMatching E))
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), .empty E⟩⟩ Finset.card
  exact ⟨M, (mem_filter.mp hM).2, he⟩

theorem matchingNumber_le_sum [DecidableEq V] {A : Type*} [AddCommMonoidWithOne A] [PartialOrder A]
    [IsOrderedAddMonoid A] (he : Loopless E) (z : V → A)
    (hz : ∀ v, 0 ≤ z v) (hp : ∀ a b, s(a, b) ∈ E → 1 ≤ z a + z b) :
    (matchingNumber E : A) ≤ ∑ v ∈ cover E, z v := by
  obtain ⟨M, hM, h⟩ := exists_max_card E
  have hs : cover M ⊆ cover E := by
    intro v hv
    obtain ⟨e, he, hi⟩ := mem_cover.mp hv
    exact mem_cover.mpr ⟨e, hM.subset he, hi⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun v _ _ => hz v)
  rw [cover, sum_biUnion hM.pairwiseDisjoint, h,
    show (M.card : A) = ∑ _e ∈ M, (1 : A) by simp]
  refine sum_le_sum ?_
  intro e h
  induction e using Sym2.ind with
  | mk a b =>
    have hab : a ≠ b := fun h' => he _ (hM.subset h) (Sym2.mk_isDiag_iff.mpr h')
    rw [Sym2.toFinset_mk_eq, sum_pair hab]
    exact hp _ _ (hM.subset h)

theorem matchingNumber_le_cover (he : Loopless E) {F : Finset V}
    (hf : ∀ a b, s(a, b) ∈ E → a ∈ F ∨ b ∈ F) : matchingNumber E ≤ F.card := by
  classical
  have h := matchingNumber_le_sum he (fun v => if v ∈ F then (1 : ℕ) else 0)
    (fun _ => Nat.zero_le _) (by
      intro a b hab
      rcases hf _ _ hab with ha | hb <;> simp [*])
  rw [Nat.cast_id, ← card_filter] at h
  exact h.trans (card_le_card fun v hv => (mem_filter.mp hv).2)

/-- **König's theorem.** In a finite bipartite graph a vertex cover
exists with exactly as many vertices as there are edges in a maximum
matching. The cover uses only endpoints of edges. -/
theorem Bipartite.IsBipartite.exists_cover [DecidableEq V] [Finite V] {side : V → Bool}
    (he : IsBipartite E side) :
    ∃ F ⊆ cover E, F.card = matchingNumber E ∧ ∀ a b, s(a, b) ∈ E → a ∈ F ∨ b ∈ F := by
  obtain ⟨M, x, hM, hx, hf, ht, hu⟩ := exists_vertex_certificate (w := fun _ => 1) he
  let p := fun v => if side v then 0 < x v else 1 ≤ x v
  classical
  have hm (v) (h : p v) : v ∈ cover M := by
    by_contra hn
    unfold p at h
    rw [hu _ hn] at h
    split at h <;> exact absurd h (by decide)
  let F := (cover M).filter p
  have hp (v) : v ∈ F ↔ p v := ⟨fun h => (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨hm v h, h⟩⟩
  have hne (a b) (hab : s(a, b) ∈ E) : a ≠ b := fun h => he a b hab (congrArg side h)
  have hc (a b) (h : s(a, b) ∈ E) : a ∈ F ∨ b ∈ F := by
    rw [hp, hp]
    have hi := hf _ h
    rw [pot_mk _ (hne _ _ h)] at hi
    have hn := he a b h
    by_contra! h'
    unfold p at h'
    cases ha : side a <;> cases hb : side b <;>
      simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, not_lt, not_le] at hn h' <;>
      first | contradiction | linarith
  refine ⟨F, ?_, le_antisymm ?_ (matchingNumber_le_cover he.loopless hc), hc⟩
  · intro v hv
    obtain ⟨e, h, hi⟩ := mem_cover.mp (mem_filter.mp hv).1
    exact mem_cover.mpr ⟨e, hM.subset h, hi⟩
  · refine le_trans ?_ hM.card_le
    unfold F
    rw [card_filter, cover, sum_biUnion hM.pairwiseDisjoint]
    calc
      _ ≤ ∑ _e ∈ M, (1 : ℕ) := by
        refine sum_le_sum ?_
        intro e h
        induction e using Sym2.ind with
        | mk a b =>
          have hab := hM.subset h
          have hi := ht _ h
          rw [pot_mk _ (hne _ _ hab)] at hi
          rw [Sym2.toFinset_mk_eq, sum_pair (hne _ _ hab)]
          have hn := he a b hab
          cases ha : side a <;> cases hb : side b <;>
            simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] at hn ⊢ <;>
            first | contradiction | (split_ifs <;> first | decide | linarith)
      _ = M.card := by simp

/-- Pair two disjoint, injectively indexed lists of vertices to certify
a matching lower bound. -/
theorem le_matchingNumber_of_pairs {α : Type*} (s : Finset α) (f g : α → V)
    (hf : Set.InjOn f s) (hg : Set.InjOn g s)
    (hd : ∀ i ∈ s, ∀ j ∈ s, f i ≠ g j) (he : ∀ i ∈ s, s(f i, g i) ∈ E) :
    s.card ≤ matchingNumber E := by
  classical
  let p := fun i => s(f i, g i)
  have eq {i j v} (hi : i ∈ s) (hj : j ∈ s) (h : v ∈ p i) (h' : v ∈ p j) : i = j := by
    rcases Sym2.mem_iff.mp h with rfl | rfl <;> rcases Sym2.mem_iff.mp h' with h | h
    · exact hf hi hj h
    · exact (hd i hi j hj h).elim
    · exact (hd j hj i hi h.symm).elim
    · exact hg hi hj h
  have hm : IsMatching E (s.image p) := by
    constructor
    · intro e h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact he i hi
    · intro a ha b hb v hv hw
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
      exact congrArg p (eq hi hj hv hw)
  have hinj : Set.InjOn p s := by
    intro i hi j hj h
    have hmem : f i ∈ p i := by simp [p]
    exact eq hi hj hmem (h ▸ hmem)
  exact (card_image_of_injOn hinj).symm.le.trans hm.card_le

theorem matchingNumber_empty : matchingNumber (∅ : Finset (Sym2 V)) = 0 := by
  obtain ⟨M, hM, he⟩ := exists_max_card (∅ : Finset (Sym2 V))
  rw [he, subset_empty.mp hM.subset, card_empty]

end Edmonds
