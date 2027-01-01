/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Graphs.RelativeCyclePath
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-!
# Lattice paths as words of steps

A walk in an abelian group `V` (a lattice) that starts at `a` is described by the list `l` of its
steps. `stepEdges a l` is the list of edges it traverses. This file translates graph walks into
words and back: the edges of a walk, the ends of a closed or open walk modulo two, and the fact that
a walk that repeats no edge is non-backtracking.

## Main statements

* `exists_stepEdges_eq_edges`: every graph walk is described by a word of steps.
* `sum_incidence_stepEdges`: modulo two, a walk has its ends at its first and its last vertex.
* `isChain_ne_neg_of_nodup`: a walk without repeated edges never reverses a step.
-/

open Finset

variable {V : Type*} [AddCommGroup V]

/-- The edges traversed by the walk with steps `l` that starts at `a`. -/
def stepEdges : V → List V → List (Sym2 V)
  | _, [] => []
  | a, x :: l => s(a, a + x) :: stepEdges (a + x) l

@[simp] theorem stepEdges_nil (a : V) : stepEdges a [] = [] := rfl

@[simp] theorem stepEdges_cons (a x : V) (l : List V) :
    stepEdges a (x :: l) = s(a, a + x) :: stepEdges (a + x) l := rfl

@[simp] theorem length_stepEdges (a : V) (l : List V) : (stepEdges a l).length = l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp [ih]

/-- All vertices visited by the step word, including the two ends. -/
def stepVertices : V → List V → List V
  | a, [] => [a]
  | a, x :: l => a :: stepVertices (a + x) l

theorem endpoint_mem_stepVertices (a : V) (l : List V) : a + l.sum ∈ stepVertices a l := by
  induction l generalizing a with
  | nil => simp [stepVertices]
  | cons x l ih =>
    rw [stepVertices,List.sum_cons,← add_assoc]
    exact List.mem_cons_of_mem _ (ih _)

/-- A step description retaining both the edges and all visited vertices.
In particular, a simple path has a word with no repeated vertex. -/
theorem exists_stepEdges_with_support {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    ∃ l : List V, stepEdges a l = p.edges ∧ a + l.sum = b ∧ stepVertices a l = p.support ∧
      ∀ x ∈ l, ∃ u, s(u, u + x) ∈ p.edges := by
  induction p with
  | nil => exact ⟨[], by simp [stepVertices]⟩
  | @cons u v w h p ih =>
    obtain ⟨l, h1, h2, hs, h3⟩ := ih
    refine ⟨(v - u) :: l, by simp [h1], by rw [List.sum_cons, ← h2]; abel,
      by simp [stepVertices,hs], ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨u, by simp⟩
    · obtain ⟨u', hu'⟩ := h3 x hx
      exact ⟨u', by simp [hu']⟩

/-- Every walk in a graph on `V` is described by the word of its steps. -/
theorem exists_stepEdges_eq_edges {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    ∃ l : List V, stepEdges a l = p.edges ∧ a + l.sum = b ∧
      ∀ x ∈ l, ∃ u, s(u, u + x) ∈ p.edges := by
  obtain ⟨l,hl,he,-,h⟩ := exists_stepEdges_with_support p
  exact ⟨l,hl,he,h⟩

/-- Modulo two, the ends of the edges of a walk in `S` are its first and last vertex. -/
theorem sum_incidence_stepEdges (S : Set V) (a : V) (l : List V) :
    ((stepEdges a l).map (Sym2.incidence S)).sum = s(a, a + l.sum).incidence S := by
  classical
  induction l generalizing a with
  | nil => simp [Sym2.incidence_mk, CharTwo.add_self_eq_zero]
  | cons x l ih =>
    simp only [stepEdges_cons, List.map_cons, List.sum_cons, ih, Sym2.incidence_mk, add_assoc]
    rw [CharTwo.add_cancel_left]

/-- A walk that repeats no edge never reverses a step. -/
theorem isChain_ne_neg_of_nodup {a : V} {l : List V} (h : (stepEdges a l).Nodup) :
    l.IsChain fun x y => y ≠ -x := by
  induction l generalizing a with
  | nil => exact List.isChain_nil
  | cons x l ih =>
    rw [stepEdges_cons, List.nodup_cons] at h
    refine List.isChain_cons.2 ⟨fun y hy => ?_, ih h.2⟩
    rintro rfl
    cases l with
    | nil => simp at hy
    | cons z l =>
      obtain rfl : z = -x := by simpa using hy
      exact h.1 (by simp [Sym2.eq_swap])

/-- A function of the edges that depends only on the step has the same product over the edges and
over the steps. -/
theorem map_stepEdges {M : Type*} {g : Sym2 V → M} {w : V → M} (hg : ∀ u x, g s(u, u + x) = w x)
    (a : V) (l : List V) : (stepEdges a l).map g = l.map w := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp [hg, ih]

/-- The growth of an additive height along a walk is at most its length. -/
theorem map_sum_le_length {h : V →+ ℤ} {l : List V} (hl : ∀ x ∈ l, h x ≤ 1) :
    h l.sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := hl x (by simp)
    have h2 := ih fun y hy => hl y (by simp [hy])
    simp only [List.sum_cons, map_add, List.length_cons, Nat.cast_add, Nat.cast_one]
    omega

omit [AddCommGroup V] in
open Classical in
/-- A path that meets `T` only in its end vertices has at most two edges that touch `T`. -/
theorem card_filter_edges_touch_le_two [DecidableEq V] {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) {T : Set V} (hT : ∀ v ∈ p.support, v ∈ T → v = a ∨ v = b) :
    (p.edges.toFinset.filter fun e => ∃ v ∈ e, v ∈ T).card ≤ 2 := by
  by_cases hnil : p.Nil
  · have : p.edges = [] := SimpleGraph.Walk.edges_eq_nil.2 hnil
    simp [this]
  have hsub : (p.edges.toFinset.filter fun e => ∃ v ∈ e, v ∈ T) ⊆
      {s(a, p.snd), s(p.penultimate, b)} := by
    intro e he
    obtain ⟨he, v, hve, hvT⟩ := mem_filter.1 he
    rw [List.mem_toFinset] at he
    have hv := p.mem_support_of_mem_edges he hve
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.1 hve
    rcases hT v hv hvT with rfl | rfl
    · have := hp.eq_snd_of_mem_edges he
      simp [this]
    · have := hp.eq_penultimate_of_mem_edges he
      simp [this, Sym2.eq_swap]
  exact (card_le_card hsub).trans card_le_two
