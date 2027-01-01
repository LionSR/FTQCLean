/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Limits.CodeBounds.WeightFourGraph

/-!
# Sets of at most four edges that meet every vertex evenly

Let `B` be a set of at most four edges of a multigraph that meets every vertex in `0` or `2` edges
(a `Z` check of weight at most `4` that commutes with the vertex `X` checks and passes each vertex
at most once). Then the two edges `e`, `f` of `B` at a vertex `v` close up into a cycle of length
`2`, `3` or `4` (`WeightFour.cycle_cases`), so they are linked at `v` (`WeightFour.linked_of_even`).
If moreover `B` contains no two parallel edges together with further edges, `B` lies on one closed
walk of length at most `4` (`WeightFour.onShortWalk_of_even`).
-/

open Finset

namespace WeightFour

variable {ι V : Type*} [Fintype ι] [DecidableEq V] {s t : ι → V}

theorem eq_or_eq_of_joins_of_mem_star {e : ι} {x y z : V} (hj : Joins s t e x y)
    (hz : e ∈ star s t z) : z = x ∨ z = y := by
  simp only [star, mem_filter, mem_univ, true_and] at hz
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hz with h | h <;> subst_vars <;> simp

omit [Fintype ι] [DecidableEq V] in
theorem ne_of_joins (hst : ∀ e, s e ≠ t e) {e : ι} {x y : V} (hj : Joins s t e x y) : x ≠ y := by
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact hst e
  · rw [← h1, ← h2]; exact (hst e).symm

variable [DecidableEq ι]

/-- `B` meets every vertex in `0` or `2` edges. -/
def EvenAt (s t : ι → V) (B : Finset ι) : Prop :=
  ∀ v, (B ∩ star s t v).card = 0 ∨ (B ∩ star s t v).card = 2

theorem eq_or_eq_of_evenAt {B : Finset ι} (hB : EvenAt s t B) {v : V} {a b g : ι}
    (ha : a ∈ B ∩ star s t v) (hb : b ∈ B ∩ star s t v) (hab : a ≠ b) (hg : g ∈ B ∩ star s t v) :
    g = a ∨ g = b := by
  by_contra h
  push Not at h
  have := three_le_card ha hb hg hab (Ne.symm h.1) (Ne.symm h.2)
  rcases hB v with h' | h' <;> omega

theorem exists_other_of_evenAt {B : Finset ι} (hB : EvenAt s t B) {v : V} {e : ι}
    (he : e ∈ B ∩ star s t v) : ∃ f ∈ B ∩ star s t v, f ≠ e := by
  rcases hB v with h | h
  · rw [card_eq_zero] at h
    rw [h] at he
    exact absurd he (notMem_empty e)
  · obtain ⟨x, y, hxy, hxy'⟩ := card_eq_two.1 h
    rw [hxy'] at he ⊢
    rcases mem_insert.1 he with rfl | he
    · exact ⟨y, by simp, Ne.symm hxy⟩
    · rw [mem_singleton] at he
      subst he
      exact ⟨x, by simp, hxy⟩

theorem mem_inter_star {B : Finset ι} {e : ι} {x y : V} (heB : e ∈ B) (hj : Joins s t e x y) :
    e ∈ B ∩ star s t x := mem_inter.2 ⟨heB, mem_star_of_joins hj⟩

/-- **The cycle through two edges at a vertex.** -/
theorem cycle_cases (hst : ∀ e, s e ≠ t e) {B : Finset ι} (hB4 : B.card ≤ 4) (hB : EvenAt s t B)
    {v : V} {e f : ι} (he : e ∈ B ∩ star s t v) (hf : f ∈ B ∩ star s t v) (hef : e ≠ f) :
    other s t f v = other s t e v ∨
      (∃ b ∈ B, Joins s t b (other s t e v) (other s t f v) ∧ b ≠ e ∧ b ≠ f) ∨
      ∃ x b c, b ∈ B ∧ c ∈ B ∧ Joins s t b (other s t e v) x ∧ Joins s t c x (other s t f v) ∧
        b ≠ e ∧ c ≠ f ∧ b ≠ c ∧ b ≠ f ∧ c ≠ e := by
  have heB := (mem_inter.1 he).1
  have hfB := (mem_inter.1 hf).1
  set u := other s t e v with hu
  have hju : Joins s t e v u := joins_other (mem_inter.1 he).2
  obtain ⟨b, hb, hbe⟩ := exists_other_of_evenAt hB (mem_inter_star heB hju.symm)
  have hbB := (mem_inter.1 hb).1
  set r := other s t b u with hr
  have hjb : Joins s t b u r := joins_other (mem_inter.1 hb).2
  by_cases hrv : r = v
  · rw [hrv] at hjb
    have hbf : b = f :=
      (eq_or_eq_of_evenAt hB he hf hef (mem_inter_star hbB hjb.symm)).resolve_left hbe
    subst hbf
    left
    exact other_eq_of_joins hst hjb.symm
  have hru : r ≠ u := (ne_of_joins hst hjb).symm
  obtain ⟨c, hc, hcb⟩ := exists_other_of_evenAt hB (mem_inter_star hbB hjb.symm)
  have hcB := (mem_inter.1 hc).1
  set x := other s t c r with hx
  have hjc : Joins s t c r x := joins_other (mem_inter.1 hc).2
  have hce : c ≠ e := by
    rintro rfl
    rcases eq_or_eq_of_joins_of_mem_star hju (mem_star_of_joins hjc) with h | h
    · exact hrv h
    · exact hru h
  by_cases hxv : x = v
  · rw [hxv] at hjc
    have hcf : c = f :=
      (eq_or_eq_of_evenAt hB he hf hef (mem_inter_star hcB hjc.symm)).resolve_left hce
    subst hcf
    right; left
    refine ⟨b, hbB, ?_, hbe, Ne.symm hcb⟩
    rw [other_eq_of_joins hst hjc.symm]
    exact hjb
  have hxr : x ≠ r := (ne_of_joins hst hjc).symm
  have hxu : x ≠ u := by
    intro hxu'
    rw [hxu'] at hjc
    rcases eq_or_eq_of_evenAt hB (mem_inter_star heB hju.symm) (mem_inter_star hbB hjb) hbe.symm
      (mem_inter_star hcB hjc.symm) with h | h
    · exact hce h
    · exact hcb h
  obtain ⟨c', hc', hc'c⟩ := exists_other_of_evenAt hB (mem_inter_star hcB hjc.symm)
  have hc'B := (mem_inter.1 hc').1
  have hc'x := (mem_inter.1 hc').2
  have hc'f : c' = f := by
    by_contra hne
    have h1 : c' ≠ e := fun h => by
      subst h
      rcases eq_or_eq_of_joins_of_mem_star hju hc'x with h | h
      · exact hxv h
      · exact hxu h
    have h2 : c' ≠ b := fun h => by
      subst h
      rcases eq_or_eq_of_joins_of_mem_star hjb hc'x with h | h
      · exact hxu h
      · exact hxr h
    have h3 : b ≠ f := fun h => by
      subst h
      rcases eq_or_eq_of_joins_of_mem_star hjb (mem_inter.1 hf).2 with h | h
      · exact (ne_of_joins hst hju) h
      · exact hrv h.symm
    have h4 : c ≠ f := fun h => by
      subst h
      rcases eq_or_eq_of_joins_of_mem_star hjc (mem_inter.1 hf).2 with h | h
      · exact hrv h.symm
      · exact hxv h.symm
    exact false_of_five hB4 heB hbB hcB hc'B hfB hbe.symm hce.symm (Ne.symm h1) hef
      (Ne.symm hcb) (Ne.symm h2) h3 (Ne.symm hc'c) h4 hne
  subst hc'f
  right; right
  have hfo : other s t c' v = x := by
    have hjf : Joins s t c' v (other s t c' v) := joins_other (mem_inter.1 hf).2
    rcases eq_or_eq_of_joins_of_mem_star hjf hc'x with h | h
    · exact absurd h hxv
    · exact h.symm
  refine ⟨r, b, c, hbB, hcB, hjb, by rw [hfo]; exact hjc, hbe, Ne.symm hc'c, Ne.symm hcb, ?_, hce⟩
  rintro rfl
  rcases eq_or_eq_of_joins_of_mem_star hjb (mem_inter.1 hf).2 with h | h
  · exact (ne_of_joins hst hju) h
  · exact hrv h.symm

/-- **Two edges of `B` at a vertex are linked there.** -/
theorem linked_of_evenAt (hst : ∀ e, s e ≠ t e) {B : Finset ι} (hB4 : B.card ≤ 4)
    (hB : EvenAt s t B) {v : V} {e f : ι} (he : e ∈ B ∩ star s t v) (hf : f ∈ B ∩ star s t v)
    (hef : e ≠ f) : Linked s t v e f := by
  refine ⟨(mem_inter.1 he).2, (mem_inter.1 hf).2, hef, ?_⟩
  rcases cycle_cases hst hB4 hB he hf hef with
    h | ⟨b, -, hb, -⟩ | ⟨x, b, c, -, -, hb, hc, hbe, hcf, -⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl ⟨b, hb⟩)
  · exact Or.inr (Or.inr ⟨x, b, c, hb, hc, hbe, hcf⟩)

/-- **`B` lies on one closed walk of length at most `4`**, unless it consists of two parallel edges
and further edges (excluded by `hsplit`). -/
theorem onShortWalk_of_evenAt (hst : ∀ e, s e ≠ t e) {B : Finset ι} (hB4 : B.card ≤ 4)
    (hB : EvenAt s t B)
    (hsplit : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → Joins s t a (s b) (t b) → ∀ g ∈ B, g = a ∨ g = b)
    (v0 : V) : OnShortWalk s t B := by
  rcases B.eq_empty_or_nonempty with hne | ⟨e, heB⟩
  · exact ⟨v0, v0, v0, v0, Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl, by simp [hne]⟩
  set v := s e
  have he : e ∈ B ∩ star s t v := mem_inter.2 ⟨heB, by simp [star, v]⟩
  obtain ⟨f, hf, hfe⟩ := exists_other_of_evenAt hB he
  have hfB := (mem_inter.1 hf).1
  have hju : Joins s t e v (other s t e v) := joins_other (mem_inter.1 he).2
  have hjf : Joins s t f v (other s t f v) := joins_other (mem_inter.1 hf).2
  rcases cycle_cases hst hB4 hB he hf (Ne.symm hfe) with h1 | ⟨b, hbB, hjb, hbe, hbf⟩ |
      ⟨x, b, c, hbB, hcB, hjb, hjc, hbe, hcf, hbc, hbf, hce⟩
  · -- two parallel edges
    have hpar : Joins s t f (s e) (t e) := by
      have : other s t e v = t e := by simp [other, v]
      rw [h1, this] at hjf
      exact hjf
    refine ⟨v, other s t e v, other s t e v, other s t e v, Or.inr ⟨e, hju⟩, Or.inl rfl,
      Or.inl rfl, Or.inr ⟨e, hju.symm⟩, fun g hg => ?_⟩
    rcases hsplit f hfB e heB hfe hpar g hg with rfl | rfl
    · left; rw [← h1]; exact hjf
    · left; exact hju
  · -- a triangle
    refine ⟨v, other s t e v, other s t f v, other s t f v, Or.inr ⟨e, hju⟩, Or.inr ⟨b, hjb⟩,
      Or.inl rfl, Or.inr ⟨f, hjf.symm⟩, fun g hg => ?_⟩
    by_cases hgL : g ∈ ({e, b, f} : Finset ι)
    · simp only [mem_insert, mem_singleton] at hgL
      rcases hgL with rfl | rfl | rfl
      · exact Or.inl hju
      · exact Or.inr (Or.inl hjb)
      · exact Or.inr (Or.inr (Or.inr hjf.symm))
    · exfalso
      simp only [mem_insert, mem_singleton, not_or] at hgL
      obtain ⟨hge, hgb, hgf⟩ := hgL
      set u := other s t e v
      set r := other s t f v
      have hgy : g ∈ B ∩ star s t (s g) := mem_inter.2 ⟨hg, by simp [star]⟩
      have hbu : b ∈ B ∩ star s t u := mem_inter_star hbB hjb
      have hbr : b ∈ B ∩ star s t r := mem_inter_star hbB hjb.symm
      have heu : e ∈ B ∩ star s t u := mem_inter_star heB hju.symm
      have hfr : f ∈ B ∩ star s t r := mem_inter_star hfB hjf.symm
      have hyv : s g ≠ v := fun h => by
        rw [h] at hgy
        rcases eq_or_eq_of_evenAt hB he hf (Ne.symm hfe) hgy with h | h
        · exact hge h
        · exact hgf h
      have hyu : s g ≠ u := fun h => by
        rw [h] at hgy
        rcases eq_or_eq_of_evenAt hB heu hbu (Ne.symm hbe) hgy with h | h
        · exact hge h
        · exact hgb h
      have hyr : s g ≠ r := fun h => by
        rw [h] at hgy
        rcases eq_or_eq_of_evenAt hB hbr hfr hbf hgy with h | h
        · exact hgb h
        · exact hgf h
      obtain ⟨g', hg', hg'g⟩ := exists_other_of_evenAt hB hgy
      have hg'B := (mem_inter.1 hg').1
      have hg's := (mem_inter.1 hg').2
      have h1 : g' ≠ e := fun h => by
        rw [h] at hg's
        rcases eq_or_eq_of_joins_of_mem_star hju hg's with h | h
        · exact hyv h
        · exact hyu h
      have h2 : g' ≠ b := fun h => by
        rw [h] at hg's
        rcases eq_or_eq_of_joins_of_mem_star hjb hg's with h | h
        · exact hyu h
        · exact hyr h
      have h3 : g' ≠ f := fun h => by
        rw [h] at hg's
        rcases eq_or_eq_of_joins_of_mem_star hjf hg's with h | h
        · exact hyv h
        · exact hyr h
      exact false_of_five hB4 heB hbB hfB hg hg'B hbe.symm (Ne.symm hfe) (Ne.symm hge)
        (Ne.symm h1) hbf (Ne.symm hgb) (Ne.symm h2) (Ne.symm hgf) (Ne.symm h3) (Ne.symm hg'g)
  · -- a square
    refine ⟨v, other s t e v, x, other s t f v, Or.inr ⟨e, hju⟩, Or.inr ⟨b, hjb⟩,
      Or.inr ⟨c, hjc⟩, Or.inr ⟨f, hjf.symm⟩, fun g hg => ?_⟩
    by_contra hno
    have hge : g ≠ e := fun h => hno (Or.inl (h ▸ hju))
    have hgb : g ≠ b := fun h => hno (Or.inr (Or.inl (h ▸ hjb)))
    have hgc : g ≠ c := fun h => hno (Or.inr (Or.inr (Or.inl (h ▸ hjc))))
    have hgf : g ≠ f := fun h => hno (Or.inr (Or.inr (Or.inr (h ▸ hjf.symm))))
    exact false_of_five hB4 heB hbB hcB hfB hg hbe.symm hce.symm (Ne.symm hfe) (Ne.symm hge) hbc hbf
      (Ne.symm hgb) hcf (Ne.symm hgc) (Ne.symm hgf)

end WeightFour
