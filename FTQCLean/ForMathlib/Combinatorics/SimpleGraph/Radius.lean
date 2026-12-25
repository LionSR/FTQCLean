/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Radii of unions of sets with centres

In a graph `G`, say that a set of vertices `A` has *centre* `a` and *radius* `r` if every
vertex of `A` is reachable from `a` at distance at most `r`. Two such sets that share a vertex
have a common centre of radius the sum of the two radii (`exists_center_of_common`): when
`r' ≤ r`, move the centre `a` of the larger set by `r'` steps along a shortest walk towards the
shared vertex. Iterating along the links of a second graph `Γ`, a `Γ`-connected set covered by
sets with centres, each link of `Γ` inside one of them, has a centre of radius the sum of their
radii (`exists_center_of_pieces`).

This is the radius bookkeeping of the cluster growth of the union-find decoder
(Delfosse–Nickerson, arXiv:1709.06218v3, proof of Theorem 1), where it replaces the printed
diameter bound (`docs/paper-gaps/dn17_cluster_diameter.tex`). The statements are standard facts
about graph metrics; they are not statements of the source.
-/

namespace SimpleGraph

variable {N : Type*} {G : SimpleGraph N}

/-- **Two sets with centres sharing a vertex have a common centre of radius the sum of the
radii.** If every vertex of `A` lies within `r` of `a`, every vertex of `B` within `r'` of `b`,
and `x` lies in both, some vertex `c` has every vertex of `A ∪ B` within `r + r'`. -/
theorem exists_center_of_common {A B : N → Prop} {a b x : N} {r r' : ℕ}
    (hA : ∀ y, A y → G.Reachable a y ∧ G.dist a y ≤ r)
    (hB : ∀ y, B y → G.Reachable b y ∧ G.dist b y ≤ r') (hxA : A x) (hxB : B x) :
    ∃ c, ∀ y, A y ∨ B y → G.Reachable c y ∧ G.dist c y ≤ r + r' := by
  -- the case of a larger first set
  have key : ∀ {A B : N → Prop} {a b : N} {r r' : ℕ}, r' ≤ r →
      (∀ y, A y → G.Reachable a y ∧ G.dist a y ≤ r) →
      (∀ y, B y → G.Reachable b y ∧ G.dist b y ≤ r') → A x → B x →
      ∃ c, ∀ y, A y ∨ B y → G.Reachable c y ∧ G.dist c y ≤ r + r' := by
    intro A B a b r r' hrr hA hB hxA hxB
    obtain ⟨hax, hdax⟩ := hA x hxA
    obtain ⟨hbx, hdbx⟩ := hB x hxB
    obtain ⟨p, hp⟩ := hax.exists_walk_length_eq_dist
    refine ⟨p.getVert r', fun y hy => ?_⟩
    have hca : G.dist (p.getVert r') a ≤ r' := by
      rw [dist_comm]
      exact (dist_le (p.take r')).trans (by rw [Walk.take_length]; exact min_le_left _ _)
    have hcx : G.dist (p.getVert r') x ≤ G.dist a x - r' := by
      refine (dist_le (p.drop r')).trans ?_
      rw [Walk.drop_length, hp]
    have hrca : G.Reachable (p.getVert r') a := (p.take r').reachable.symm
    have hrcx : G.Reachable (p.getVert r') x := (p.drop r').reachable
    rcases hy with hy | hy
    · obtain ⟨hay, hday⟩ := hA y hy
      have := hrca.dist_triangle_left y
      exact ⟨hrca.trans hay, by omega⟩
    · obtain ⟨hby, hdby⟩ := hB y hy
      have h1 := hrcx.dist_triangle_left y
      have h2 := hbx.symm.dist_triangle_left y
      rw [dist_comm (u := x) (v := b)] at h2
      exact ⟨hrcx.trans (hbx.symm.trans hby), by omega⟩
  rcases le_total r' r with h | h
  · exact key h hA hB hxA hxB
  · obtain ⟨c, hc⟩ := key h hB hA hxB hxA
    exact ⟨c, fun y hy => by rw [add_comm]; exact hc y hy.symm⟩

/-- **A connected union of sets with centres has a centre of radius the sum of the radii.**
Let `A i` (`i ∈ I`) have centre `a i` and radius `r i` in `G`. If every link of `Γ` leaving a
vertex `Γ`-reachable from `q` has both ends in one `A i`, then every vertex `Γ`-reachable from
`q` lies within `∑ i ∈ I, r i` of a single centre. -/
theorem exists_center_of_pieces {Γ : SimpleGraph N} {ι : Type*} (I : Finset ι)
    (A : ι → N → Prop) (a : ι → N) (r : ι → ℕ)
    (hA : ∀ i ∈ I, ∀ y, A i y → G.Reachable (a i) y ∧ G.dist (a i) y ≤ r i) (q : N)
    (hedge : ∀ x y, Γ.Reachable q x → Γ.Adj x y → ∃ i ∈ I, A i x ∧ A i y) :
    ∃ c, ∀ x, Γ.Reachable q x → G.Reachable c x ∧ G.dist c x ≤ ∑ i ∈ I, r i := by
  classical
  -- grow the covered set `{q} ∪ ⋃_{j ∈ J} A j` one piece at a time
  have step : ∀ n : ℕ, ∃ J ⊆ I, ∃ c, (∀ y, (y = q ∨ ∃ j ∈ J, A j y) →
      G.Reachable c y ∧ G.dist c y ≤ ∑ j ∈ J, r j) ∧
      (n ≤ J.card ∨ ∀ x, Γ.Reachable q x → x = q ∨ ∃ j ∈ J, A j x) := by
    intro n
    induction n with
    | zero =>
      refine ⟨∅, Finset.empty_subset _, q, fun y hy => ?_, Or.inl (Nat.zero_le _)⟩
      rcases hy with rfl | ⟨j, hj, -⟩
      · exact ⟨Reachable.refl _, by simp⟩
      · exact absurd hj (Finset.notMem_empty j)
    | succ n ih =>
      obtain ⟨J, hJI, c, hc, hcov⟩ := ih
      by_cases hall : ∀ x, Γ.Reachable q x → x = q ∨ ∃ j ∈ J, A j x
      · exact ⟨J, hJI, c, hc, Or.inr hall⟩
      have hnJ : n ≤ J.card := hcov.resolve_right hall
      push Not at hall
      obtain ⟨x, ⟨p⟩, hxq, hxJ⟩ := hall
      obtain ⟨d, hd, hdU, hdU'⟩ := p.exists_boundary_dart
        {y | y = q ∨ ∃ j ∈ J, A j y} (Or.inl rfl) (by
          rintro (h | ⟨j, hj, hjx⟩)
          · exact hxq h
          · exact hxJ j hj hjx)
      have hreach : Γ.Reachable q d.fst :=
        (p.takeUntil d.fst (p.dart_fst_mem_support_of_mem_darts hd)).reachable
      obtain ⟨i, hiI, hix, hiy⟩ := hedge _ _ hreach d.adj
      have hiJ : i ∉ J := fun hiJ => hdU' (Or.inr ⟨i, hiJ, hiy⟩)
      obtain ⟨c', hc'⟩ := exists_center_of_common (A := fun y => y = q ∨ ∃ j ∈ J, A j y)
        hc (hA i hiI) hdU hix
      refine ⟨insert i J, Finset.insert_subset hiI hJI, c', fun y hy => ?_, Or.inl ?_⟩
      · rw [Finset.sum_insert hiJ, add_comm]
        refine hc' y ?_
        rcases hy with rfl | ⟨j, hj, hjy⟩
        · exact Or.inl (Or.inl rfl)
        · rcases Finset.mem_insert.1 hj with rfl | hj
          · exact Or.inr hjy
          · exact Or.inl (Or.inr ⟨j, hj, hjy⟩)
      · rw [Finset.card_insert_of_notMem hiJ]
        omega
  obtain ⟨J, hJI, c, hc, hcov⟩ := step (I.card + 1)
  have hall : ∀ x, Γ.Reachable q x → x = q ∨ ∃ j ∈ J, A j x := by
    refine hcov.resolve_left fun h => ?_
    have := Finset.card_le_card hJI
    omega
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hc x (hall x hx)
  exact ⟨h1, h2.trans (Finset.sum_le_sum_of_subset hJI)⟩

end SimpleGraph
