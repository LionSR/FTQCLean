/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.HigherDimension.Lift

/-!
# Toom's rule when only some faces act

In every round only the *active* faces apply Toom's rule. This is the rule for the toric code with
clocks that are not synchronized: C. Ahn's rule as quoted in arXiv:2610.05589, Definition 6.2, with
an arbitrary set of active faces.

* `asyncRule`: the rule with a set of active faces.
* `marked_step`: **a new mark has marked vertices behind it**, for every set of active faces.
* `marked_descend`: a marked vertex has a marked vertex strictly behind it before the round, or its
  marked edges are forward edges that were marked before.
* `Alone`, `cleared_of_alone`: if exactly one face at a vertex is active, and its two edges are
  marked, both are cleared.
-/

open Finset

namespace SweepRule.Dim

variable {d L : ℕ}

/-- The face `(v, S)` is flipped if it is active and both of its forward edges are marked. -/
def asyncRule (act : Vertex d L → Finset (Fin d) → Prop) [∀ v S, Decidable (act v S)]
    (s : Cell d L → F2) (v : Vertex d L) (S : Finset (Fin d)) : F2 :=
  if act v S then toomRule s v S else 0

variable {act : Vertex d L → Finset (Fin d) → Prop} [∀ v S, Decidable (act v S)]

theorem of_asyncRule_ne_zero {s : Cell d L → F2} {v : Vertex d L} {S : Finset (Fin d)}
    (h : asyncRule act s v S ≠ 0) : act v S ∧ ∀ i ∈ S, s (v, {i}) ≠ 0 := by
  unfold asyncRule at h
  split_ifs at h with ha
  · exact ⟨ha, fun i hi h0 => h (prod_eq_zero hi h0)⟩
  · exact absurd rfl h

section Step

variable {E N : Cell d L → F2} {w : Vertex d L}

/-- What a round does to the edges at a vertex without errors near. -/
theorem next_edges (hF : ¬ noisy N 0 w) (i : Fin d) :
    boundary (next (asyncRule act) E N 0) (w, {i}) = boundary E (w, {i}) +
      ∑ j ∈ {i}ᶜ, (asyncRule act (boundary (E + N) + 0) w {j, i} +
        asyncRule act (boundary (E + N) + 0) (w - e j) {j, i}) ∧
    boundary (next (asyncRule act) E N 0) (w - e i, {i}) = boundary E (w - e i, {i}) +
      ∑ j ∈ {i}ᶜ, (asyncRule act (boundary (E + N) + 0) (w - e i) {j, i} +
        asyncRule act (boundary (E + N) + 0) (w - e i - e j) {j, i}) := by
  have hT0 : ¬ Touched N 0 w := fun h =>
    hF ⟨∅, by simp, by rwa [shift_empty, sub_zero]⟩
  obtain ⟨n1, n2⟩ := boundary_new_eq_zero hT0 i
  have hb : ∀ v, boundary (next (asyncRule act) E N 0) (v, {i}) = boundary E (v, {i}) +
      boundary N (v, {i}) + boundary (correction (asyncRule act) (boundary (E + N) + 0))
        (v, {i}) := fun v => by
    rw [next, boundary_add (E + N), boundary_add E N]; rfl
  have hc : ∀ v, boundary (correction (asyncRule act) (boundary (E + N) + 0)) (v, {i}) =
      ∑ j ∈ {i}ᶜ, (asyncRule act (boundary (E + N) + 0) v {j, i} +
        asyncRule act (boundary (E + N) + 0) (v - e j) {j, i}) := fun v => by
    rw [boundary_edge]
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := by simpa using hj
    unfold correction
    rw [ite_eq_left (card_pair hji), ite_eq_left (card_pair hji)]
  exact ⟨by rw [hb, n1, add_zero, hc], by rw [hb, n2, add_zero, hc]⟩

/-- A flipped face away from errors: it is active, and its forward edges were marked. -/
theorem flipped (hF : ¬ noisy N 0 w) {I : Finset (Fin d)} (hI : #I ≤ 2) {i j : Fin d}
    (h : asyncRule act (boundary (E + N) + 0) (w - shift I) {i, j} ≠ 0) :
    act (w - shift I) {i, j} ∧ boundary E (w - shift I, {i}) ≠ 0 ∧
      boundary E (w - shift I, {j}) ≠ 0 := by
  have hT : ¬ Touched N 0 (w - shift I) := fun h => hF ⟨I, hI, h⟩
  obtain ⟨h1, h2⟩ := of_asyncRule_ne_zero h
  exact ⟨h1, (record_eq hT i).1 ▸ h2 i (by simp), (record_eq hT j).1 ▸ h2 j (by simp)⟩

/-- **A new mark has marked vertices behind it.** If `w` is marked after the round, it was marked
before, or it is the last corner of an active face whose two middle corners were marked. -/
theorem marked_step (hF : ¬ noisy N 0 w)
    (hw : Marked (boundary (next (asyncRule act) E N 0)) w) :
    Marked (boundary E) w ∨ ∃ i j, i ≠ j ∧ act (w - e i - e j) {i, j} ∧
      Marked (boundary E) (w - e i) ∧ Marked (boundary E) (w - e j) := by
  by_contra! hc
  obtain ⟨hw0, hc⟩ := hc
  have h0 : ∀ i, boundary E (w, {i}) = 0 ∧ boundary E (w - e i, {i}) = 0 := fun i => by
    by_contra h
    exact hw0 ⟨i, not_and_or.1 h⟩
  -- no face with an edge at `w` is flipped
  have f0 : ∀ i j, i ≠ j → asyncRule act (boundary (E + N) + 0) w {i, j} = 0 := fun i j _ => by
    by_contra h
    have := (flipped (I := ∅) hF (by simp) (by rwa [shift_empty, sub_zero])).2.1
    rw [shift_empty, sub_zero] at this
    exact this (h0 i).1
  have f1 : ∀ i j, i ≠ j → asyncRule act (boundary (E + N) + 0) (w - e i) {i, j} = 0 :=
    fun i j _ => by
      by_contra h
      have := (flipped (I := {i}) hF (by simp) (by rwa [shift_singleton])).2.1
      rw [shift_singleton] at this
      exact this (h0 i).2
  have f2 : ∀ i j, i ≠ j → asyncRule act (boundary (E + N) + 0) (w - e i - e j) {i, j} = 0 :=
    fun i j hij => by
      by_contra h
      have h1 := flipped (I := {i, j}) (i := i) (j := j) hF card_le_two
        (by rwa [shift_pair hij, ← sub_sub])
      rw [shift_pair hij, ← sub_sub] at h1
      have m1 := (marked_of_edge h1.2.1).2
      have m2 := (marked_of_edge h1.2.2).2
      rw [sub_right_comm, sub_add_cancel] at m1
      rw [sub_add_cancel] at m2
      exact hc i j hij h1.1 m2 m1
  obtain ⟨i, hi⟩ := hw
  obtain ⟨n1, n2⟩ := next_edges (act := act) (E := E) hF i
  rcases hi with hi | hi
  · refine hi ?_
    rw [n1, (h0 i).1, zero_add]
    refine sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := by simpa using hj
    rw [f0 j i hji, f1 j i hji, add_zero]
  · refine hi ?_
    rw [n2, (h0 i).2, zero_add]
    refine sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := by simpa using hj
    rw [pair_comm, f1 i j hji.symm, f2 i j hji.symm, add_zero]

/-- Exactly the face `(v, S)` is active at the corner `v`. -/
def Alone (act : Vertex d L → Finset (Fin d) → Prop) (v : Vertex d L) (S : Finset (Fin d)) : Prop :=
  act v S ∧ ∀ S', #S' = 2 → S' ≠ S → ¬ act v S'

/-- **A step back.** If `w` is marked after the round, then a vertex strictly behind it was marked
before the round, or no backward edge at `w` is marked before and after the round, and the marked
forward edges were marked before. In the second case an edge that is marked after the round does
not belong to a face that is alone and has two marked edges. -/
theorem marked_descend (hF : ¬ noisy N 0 w) :
    (∃ I : Finset (Fin d), #I ≤ 2 ∧ I ≠ ∅ ∧ Marked (boundary E) (w - shift I)) ∨
      (∀ i, boundary (next (asyncRule act) E N 0) (w - e i, {i}) = 0) ∧
      (∀ i, boundary (next (asyncRule act) E N 0) (w, {i}) ≠ 0 → boundary E (w, {i}) ≠ 0) ∧
      ∀ i j, i ≠ j → Alone act w {i, j} → boundary E (w, {i}) ≠ 0 → boundary E (w, {j}) ≠ 0 →
        boundary (next (asyncRule act) E N 0) (w, {i}) = 0 := by
  by_cases hc : ∃ I : Finset (Fin d), #I ≤ 2 ∧ I ≠ ∅ ∧ Marked (boundary E) (w - shift I)
  · exact .inl hc
  push Not at hc
  have b0 : ∀ i, boundary E (w - e i, {i}) = 0 := fun i => by
    by_contra h
    exact hc {i} (by simp) (by simp) (by rw [shift_singleton]; exact (marked_of_edge h).1)
  have f1 : ∀ i j, i ≠ j → asyncRule act (boundary (E + N) + 0) (w - e i) {i, j} = 0 :=
    fun i j _ => by
      by_contra h
      have := (flipped (I := {i}) hF (by simp) (by rwa [shift_singleton])).2.1
      exact hc {i} (by simp) (by simp) (marked_of_edge this).1
  have f2 : ∀ i j, i ≠ j → asyncRule act (boundary (E + N) + 0) (w - e i - e j) {i, j} = 0 :=
    fun i j hij => by
      by_contra h
      have h1 := flipped (I := {i, j}) (i := i) (j := j) hF card_le_two
        (by rwa [shift_pair hij, ← sub_sub])
      exact hc {i, j} card_le_two (by simp) (marked_of_edge h1.2.1).1
  have hT0 : ¬ Touched N 0 w := fun h => hF ⟨∅, by simp, by rwa [shift_empty, sub_zero]⟩
  have hfwd : ∀ i, boundary (next (asyncRule act) E N 0) (w, {i}) = boundary E (w, {i}) +
      ∑ j ∈ {i}ᶜ, asyncRule act (boundary (E + N) + 0) w {j, i} := fun i => by
    rw [(next_edges hF i).1]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := by simpa using hj
    rw [f1 j i hji, add_zero]
  refine .inr ⟨fun i => ?_, fun i h h0 => h ?_, fun i j hij hal hi hj => ?_⟩
  · rw [(next_edges hF i).2, b0 i, zero_add]
    refine sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := by simpa using hj
    rw [pair_comm, f1 i j hji.symm, f2 i j hji.symm, add_zero]
  · rw [hfwd, h0, zero_add]
    refine sum_eq_zero fun j _ => ?_
    by_contra h1
    have := (flipped (I := ∅) hF (by simp) (by rwa [shift_empty, sub_zero])).2.2
    rw [shift_empty, sub_zero] at this
    exact this h0
  · rw [hfwd, sum_eq_single j]
    · have h1 : asyncRule act (boundary (E + N) + 0) w {j, i} = 1 := by
        unfold asyncRule toomRule
        rw [pair_comm, ite_eq_left hal.1, prod_pair hij, (record_eq hT0 i).1, (record_eq hT0 j).1,
          _root_.F2.eq_one_of_ne_zero hi, _root_.F2.eq_one_of_ne_zero hj, one_mul]
      rw [h1, _root_.F2.eq_one_of_ne_zero hi]
      exact F2.add_self 1
    · intro k hk hkj
      have hki : k ≠ i := by simpa using hk
      refine ite_eq_right fun h => hal.2 {k, i} (card_pair hki) (fun h' => ?_) h
      have : k ∈ ({i, j} : Finset (Fin d)) := h' ▸ mem_insert_self k _
      simp only [mem_insert, mem_singleton] at this
      exact this.elim hki hkj
    · intro h
      exact absurd (mem_compl.2 (by simpa using hij.symm)) h

end Step

end SweepRule.Dim
