/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.HigherDimension.Model

/-!
# Excuses for the local rules in dimension `d`

`exists_excuses`: if a vertex `w` has a syndrome after a round and no fault is near, there are
vertices `w - shift I`, `#I ≤ 2`, with a syndrome before the round, for a set `I` of directions that
does not contain a given direction, and for a set `I` that is not empty. This is the only property
of the rules that the proof of the threshold uses.
-/

open Finset

namespace SweepRule.Dim

variable {d L : ℕ}

/-- The vertex is an end of an edge of `s`. -/
def Marked (s : Cell d L → F2) (v : Vertex d L) : Prop := ∃ i, s (v, {i}) ≠ 0 ∨ s (v - e i, {i}) ≠ 0

/-- The displacement for a set of directions. -/
def shift (I : Finset (Fin d)) : Vertex d L := ∑ i ∈ I, e i

theorem shift_empty : (shift ∅ : Vertex d L) = 0 := sum_empty

theorem shift_singleton (i : Fin d) : (shift {i} : Vertex d L) = e i := sum_singleton _ _

theorem shift_pair {i j : Fin d} (h : i ≠ j) : (shift {i, j} : Vertex d L) = e i + e j :=
  sum_pair h

/-- A new error on a face at `u`, or a measurement error on an edge at `u`. -/
def Touched (N M : Cell d L → F2) (u : Vertex d L) : Prop :=
  Marked M u ∨ ∃ S I : Finset (Fin d), #S = 2 ∧ I ⊆ S ∧ N (u - shift I, S) ≠ 0

/-- The vertices near a fault, where the round is not controlled. -/
def noisy (N M : Cell d L → F2) (w : Vertex d L) : Prop :=
  ∃ I : Finset (Fin d), #I ≤ 2 ∧ Touched N M (w - shift I)

theorem marked_of_edge {s : Cell d L → F2} {v : Vertex d L} {i : Fin d} (h : s (v, {i}) ≠ 0) :
    Marked s v ∧ Marked s (v + e i) :=
  ⟨⟨i, .inl h⟩, ⟨i, .inr (by rwa [add_sub_cancel_right])⟩⟩

/-- The boundary of a chain of faces, at the two edges in the direction `i` at `v`. -/
theorem boundary_edge (E : Cell d L → F2) (v : Vertex d L) (i : Fin d) :
    boundary E (v, {i}) = ∑ j ∈ {i}ᶜ, (E (v, insert j {i}) + E (v - e j, insert j {i})) := rfl

/-- The true syndrome is closed. -/
theorem parity_boundary (E : Cell d L → F2) (v : Vertex d L) : parity (boundary E) v = 0 := by
  have h := congrFun (boundary_boundary E) (v, ∅)
  simpa [boundary, parity] using h

section

variable {E N M : Cell d L → F2} {u : Vertex d L}

theorem newErrors_eq_zero (h : ¬ Touched N M u) {S I : Finset (Fin d)} (hS : #S = 2) (hI : I ⊆ S) :
    N (u - shift I, S) = 0 := by
  by_contra h0
  exact h (.inr ⟨S, I, hS, hI, h0⟩)

/-- New errors do not change the syndrome at a vertex that they do not touch. -/
theorem boundary_new_eq_zero (h : ¬ Touched N M u) (i : Fin d) :
    boundary N (u, {i}) = 0 ∧ boundary N (u - e i, {i}) = 0 := by
  have key : ∀ j ∈ ({i} : Finset (Fin d))ᶜ, j ≠ i ∧ #(insert j {i}) = 2 := fun j hj => by
    have : j ≠ i := by simpa using hj
    exact ⟨this, card_pair this⟩
  constructor <;> rw [boundary_edge] <;> refine sum_eq_zero fun j hj => ?_ <;>
    obtain ⟨hji, hS⟩ := key j hj
  · have h1 := newErrors_eq_zero h hS (empty_subset _)
    have h2 := newErrors_eq_zero h hS (I := {j}) (by simp)
    rw [shift_empty, sub_zero] at h1
    rw [shift_singleton] at h2
    rw [h1, h2, add_zero]
  · have h1 := newErrors_eq_zero h hS (I := {i}) (by simp)
    have h2 := newErrors_eq_zero h hS (I := {i, j}) (by rw [pair_comm])
    rw [shift_singleton] at h1
    rw [shift_pair hji.symm, ← sub_sub] at h2
    rw [h1, h2, add_zero]

/-- Away from faults the record is the true syndrome. -/
theorem record_eq (h : ¬ Touched N M u) (i : Fin d) :
    (boundary (E + N) + M) (u, {i}) = boundary E (u, {i}) ∧
      (boundary (E + N) + M) (u - e i, {i}) = boundary E (u - e i, {i}) := by
  have hM : M (u, {i}) = 0 ∧ M (u - e i, {i}) = 0 := by
    by_contra hc
    rw [not_and_or] at hc
    exact h (.inl ⟨i, hc⟩)
  obtain ⟨h1, h2⟩ := boundary_new_eq_zero h i
  simp only [boundary_add, Pi.add_apply, h1, h2, hM.1, hM.2, add_zero, and_self]

theorem parity_record (h : ¬ Touched N M u) : parity (boundary (E + N) + M) u = 0 := by
  rw [← parity_boundary E u]
  exact sum_congr rfl fun i _ => by rw [(record_eq h i).1, (record_eq h i).2]

end

/-- The errors after one round. -/
def next (φ : (Cell d L → F2) → Vertex d L → Finset (Fin d) → F2) (E N M : Cell d L → F2) :
    Cell d L → F2 := E + N + correction φ (boundary (E + N) + M)

/-- **Excuses.** Let `w` have a syndrome after a round, and no fault near. For every direction `i`
there is a vertex `w - shift I`, `i ∉ I`, with a syndrome before the round, and there is one with
`I ≠ ∅`. -/
theorem exists_excuses {φ : (Cell d L → F2) → Vertex d L → Finset (Fin d) → F2} (hφ : IsEroding φ)
    {E N M : Cell d L → F2} {w : Vertex d L} (hw : Marked (boundary (next φ E N M)) w)
    (hF : ¬ noisy N M w) :
    (∀ i, ∃ I : Finset (Fin d), #I ≤ 2 ∧ i ∉ I ∧ Marked (boundary E) (w - shift I)) ∧
      ∃ I : Finset (Fin d), #I ≤ 2 ∧ I ≠ ∅ ∧ Marked (boundary E) (w - shift I) := by
  have hT : ∀ I : Finset (Fin d), #I ≤ 2 → ¬ Touched N M (w - shift I) := fun I h1 h2 =>
    hF ⟨I, h1, h2⟩
  have hsh0 : w - shift ∅ = w := by rw [shift_empty, sub_zero]
  have hT0 : ¬ Touched N M w := by simpa only [hsh0] using hT ∅ (by simp)
  have hT1 : ∀ j, ¬ Touched N M (w - e j) := fun j => by
    simpa only [shift_singleton] using hT {j} (by simp)
  have hT2 : ∀ i j, i ≠ j → ¬ Touched N M (w - e i - e j) := fun i j hij => by
    simpa only [shift_pair hij, ← sub_sub] using hT {i, j} card_le_two
  obtain ⟨s, hs⟩ : ∃ s, s = boundary (E + N) + M := ⟨_, rfl⟩
  have hrec : ∀ {u : Vertex d L}, ¬ Touched N M u → ∀ i, s (u, {i}) = boundary E (u, {i}) ∧
      s (u - e i, {i}) = boundary E (u - e i, {i}) := fun hu i => hs ▸ record_eq hu i
  have hpar : ∀ {u : Vertex d L}, ¬ Touched N M u → parity s u = 0 := fun hu =>
    hs ▸ parity_record hu
  -- the edges of a flipped face
  have hflip : ∀ {u : Vertex d L}, ¬ Touched N M u → ∀ i j, i ≠ j → φ s u {i, j} ≠ 0 →
      boundary E (u, {i}) ≠ 0 ∧ boundary E (u, {j}) ≠ 0 := fun hu i j hij h => by
    have h1 := hφ.marked s _ (hpar hu) {i, j} (card_pair hij) h
    exact ⟨(hrec hu i).1 ▸ h1 i (by simp), (hrec hu j).1 ▸ h1 j (by simp)⟩
  -- the last corner of a flipped face
  by_cases c1 : ∃ i j, i ≠ j ∧ φ s (w - e i - e j) {i, j} ≠ 0
  · obtain ⟨i, j, hij, h⟩ := c1
    obtain ⟨m1, m2⟩ := hflip (hT2 i j hij) i j hij h
    have e1 := (marked_of_edge m1).2
    have e2 := (marked_of_edge m2).2
    rw [sub_right_comm, sub_add_cancel, ← shift_singleton] at e1
    rw [sub_add_cancel, ← shift_singleton] at e2
    refine ⟨fun k => ?_, {i}, by simp, by simp, e2⟩
    by_cases hk : k = i
    · exact ⟨{j}, by simp, by simpa [hk] using hij, e1⟩
    · exact ⟨{i}, by simp, by simpa using hk, e2⟩
  -- another corner
  by_cases c2 : ∃ i j, i ≠ j ∧ φ s (w - e j) {i, j} ≠ 0
  · obtain ⟨i, j, hij, h⟩ := c2
    obtain ⟨-, m2⟩ := hflip (hT1 j) i j hij h
    obtain ⟨e1, e2⟩ := marked_of_edge m2
    rw [sub_add_cancel] at e2
    exact ⟨fun k => ⟨∅, by simp, by simp, by rwa [hsh0]⟩, {j}, by simp, by simp,
      by rwa [shift_singleton]⟩
  push Not at c1 c2
  by_cases c3 : ∃ i, boundary E (w - e i, {i}) ≠ 0
  · obtain ⟨i, hi⟩ := c3
    have m2 : Marked (boundary E) w := ⟨i, .inr hi⟩
    exact ⟨fun k => ⟨∅, by simp, by simp, by rwa [hsh0]⟩, {i}, by simp, by simp,
      by rw [shift_singleton]; exact (marked_of_edge hi).1⟩
  -- only the own faces of `w` can be flipped, and they clear all edges
  push Not at c3
  exfalso
  have hcor : ∀ (v : Vertex d L) (i j : Fin d), j ≠ i →
      correction φ s (v, insert j {i}) = φ s v (insert j {i}) := fun v i j hij =>
    ite_eq_left (card_pair hij)
  obtain ⟨i, hi⟩ := hw
  have hb : ∀ v, boundary (next φ E N M) (v, {i}) = boundary E (v, {i}) + boundary N (v, {i}) +
      boundary (correction φ s) (v, {i}) := fun v => by
    rw [next, ← hs, boundary_add (E + N), boundary_add E N]; rfl
  obtain ⟨n1, n2⟩ := boundary_new_eq_zero hT0 i
  rcases hi with hi | hi
  · refine hi ?_
    have h1 := hφ.cleared s w (hpar hT0) (fun j => by rw [(hrec hT0 j).2, c3 j]) i
    rw [(hrec hT0 i).1] at h1
    rw [hb, n1, add_zero, boundary_edge, ← h1]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := by simpa using hj
    rw [hcor _ _ _ hji, hcor _ _ _ hji, show insert j {i} = ({i, j} : Finset (Fin d)) from
      pair_comm _ _, c2 i j hji.symm, add_zero]
  · refine hi ?_
    rw [hb, n2, c3 i, add_zero, zero_add, boundary_edge]
    refine sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := by simpa using hj
    rw [hcor _ _ _ hji, hcor _ _ _ hji, c2 j i hji, show insert j {i} = ({i, j} : Finset (Fin d))
      from pair_comm _ _, c1 i j hji.symm, add_zero]

end SweepRule.Dim
