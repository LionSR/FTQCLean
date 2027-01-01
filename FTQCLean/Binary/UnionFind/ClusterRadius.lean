/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# The radius of a component is bounded by its mass

A finite graph carries a mass `m : N → ℕ` on its nodes. The mass of a component is the sum over
its nodes. This file bounds the radius of every component by its mass while edges are added to the
graph. `RadiusLE G m A` says that every component of `G` has a centre `c` with `dist c q ≤ mass` for
all its nodes `q`, and `dist c q + 1 ≤ mass` for its *active* nodes, those in `A`.

* `RadiusLE.of_le`: the bound survives when edges are added, if every new edge has an active end.
  An edge that joins two components of radius `r₁` and `r₂` gives a component of radius at most
  `r₁ + r₂`: move the centre along a path between the two centres.
* `RadiusLE.charge`: the nodes of a component may be made active when its mass grows.

The union-find decoder uses this for its clusters (`FTQCLean.Binary.UnionFind.Radius`).
-/

open Finset

namespace ClusterRadius

variable {N : Type*} [Fintype N]

open Classical in
/-- Every component of `G` has a centre from which its nodes have distance at most the mass of the
component, and its nodes in `A` have distance less than the mass. -/
def RadiusLE (G : SimpleGraph N) (m : N → ℕ) (A : Set N) : Prop :=
  ∀ p, ∃ c, G.Reachable p c ∧ ∀ q, G.Reachable p q →
    G.dist c q + (if q ∈ A then 1 else 0) ≤ ∑ r with G.Reachable p r, m r

variable {G G' : SimpleGraph N} {m m' : N → ℕ} {A : Set N}

theorem RadiusLE.dist_le (h : RadiusLE G m A) (p : N) :
    ∃ c, G.Reachable p c ∧ ∀ q, G.Reachable p q → G.dist c q ≤ ∑ r, m r := by
  classical
  obtain ⟨c, hc, h⟩ := h p
  exact ⟨c, hc, fun q hq => ((Nat.le_add_right _ _).trans (h q hq)).trans
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))⟩

theorem RadiusLE.empty (h : RadiusLE G m A) : RadiusLE G m ∅ := by
  classical
  intro p
  obtain ⟨c, hc, h⟩ := h p
  exact ⟨c, hc, fun q hq => by simpa using (Nat.le_add_right _ _).trans (h q hq)⟩

/-- **Charging.** If the mass of every component that meets `A` grows, the nodes in `A` may be made
active. -/
theorem RadiusLE.charge (h : RadiusLE G m ∅) (hm : ∀ x, m x ≤ m' x)
    (hA : ∀ a ∈ A, ∃ r, G.Reachable a r ∧ m r < m' r) : RadiusLE G m' A := by
  classical
  intro p
  obtain ⟨c, hc, h⟩ := h p
  refine ⟨c, hc, fun q hq => ?_⟩
  have h1 := h q hq
  simp only [Set.mem_empty_iff_false, ite_false, add_zero] at h1
  by_cases hqA : q ∈ A
  · obtain ⟨r, hr, hlt⟩ := hA q hqA
    have : ∑ r with G.Reachable p r, m r < ∑ r with G.Reachable p r, m' r :=
      Finset.sum_lt_sum (fun x _ => hm x) ⟨r, by simpa using hq.trans hr, hlt⟩
    rw [ite_eq_left hqA]
    omega
  · rw [ite_eq_right hqA]
    exact h1.trans (Finset.sum_le_sum fun x _ => hm x)

omit [Fintype N] in
theorem reachable_sup_edge {a b x y : N} (h : (G ⊔ SimpleGraph.edge a b).Reachable x y) :
    G.Reachable x y ∨ (G.Reachable x a ∧ G.Reachable b y) ∨
      (G.Reachable x b ∧ G.Reachable a y) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Or.inl (.refl _)
  | @cons x z y hadj w ih =>
    rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hadj
    rcases hadj with hadj | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
    · have := hadj.reachable
      rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (this.trans h)
      · exact Or.inr (Or.inl ⟨this.trans h1, h2⟩)
      · exact Or.inr (Or.inr ⟨this.trans h1, h2⟩)
    · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨.refl _, h⟩)
      · exact Or.inr (Or.inl ⟨.refl _, h2⟩)
      · exact Or.inl h2
    · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr ⟨.refl _, h⟩)
      · exact Or.inl h2
      · exact Or.inr (Or.inr ⟨.refl _, h2⟩)

omit [Fintype N] in
/-- A node on a path of length at most `r + s`, at distance at most `r` from its start and at most
`s` from its end. -/
theorem exists_between {x y : N} (w : G.Walk x y) {r s : ℕ} (hw : w.length ≤ r + s) :
    ∃ c, G.Reachable x c ∧ G.dist x c ≤ r ∧ G.dist c y ≤ s := by
  refine ⟨w.getVert r, (w.take r).reachable, ?_, ?_⟩
  · refine (SimpleGraph.dist_le (w.take r)).trans ?_
    rw [SimpleGraph.Walk.take_length]
    exact min_le_left _ _
  · refine (SimpleGraph.dist_le (w.drop r)).trans ?_
    rw [SimpleGraph.Walk.drop_length]
    omega

/-- **One new edge** with an active end. -/
theorem RadiusLE.sup_edge (h : RadiusLE G m A) {a b : N} (ha : a ∈ A) (hab : a ≠ b) :
    RadiusLE (G ⊔ SimpleGraph.edge a b) m A := by
  classical
  set G' := G ⊔ SimpleGraph.edge a b
  have hle : G ≤ G' := le_sup_left
  have hadj : G'.Adj a b := Or.inr ((SimpleGraph.edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, hab⟩)
  -- a component of `G` that is still a component of `G'`
  have hsame : ∀ p, (∀ q, G'.Reachable p q → G.Reachable p q) → ∃ c, G'.Reachable p c ∧
      ∀ q, G'.Reachable p q →
        G'.dist c q + (if q ∈ A then 1 else 0) ≤ ∑ r with G'.Reachable p r, m r := by
    intro p hp
    obtain ⟨c, hc, h⟩ := h p
    refine ⟨c, hc.mono hle, fun q hq => ?_⟩
    have h1 := h q (hp q hq)
    have h2 := (hc.symm.trans (hp q hq)).dist_anti hle
    have h3 : (univ.filter fun r => G'.Reachable p r) = univ.filter fun r => G.Reachable p r := by
      ext r
      simpa using ⟨hp r, fun hr => hr.mono hle⟩
    rw [h3]
    omega
  by_cases hr : G.Reachable a b
  · refine fun p => hsame p fun q hq => ?_
    rcases reachable_sup_edge hq with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h
    · exact h1.trans (hr.trans h2)
    · exact h1.trans (hr.symm.trans h2)
  intro p
  by_cases hpa : G'.Reachable a p
  swap
  · refine hsame p fun q hq => ?_
    rcases reachable_sup_edge hq with h | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h
    · exact absurd (h1.mono hle).symm hpa
    · exact absurd (hadj.reachable.trans (h1.mono hle).symm) hpa
  -- the component of `a` and `b`
  obtain ⟨c₁, hc₁, h₁⟩ := h a
  obtain ⟨c₂, hc₂, h₂⟩ := h b
  set W₁ := ∑ r with G.Reachable a r, m r
  set W₂ := ∑ r with G.Reachable b r, m r
  have hW : ∑ r with G'.Reachable p r, m r = W₁ + W₂ := by
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro hq
        rcases reachable_sup_edge (hpa.trans hq) with h | ⟨-, h⟩ | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hr
      · rintro (h | h)
        · exact hpa.symm.trans (h.mono hle)
        · exact hpa.symm.trans (hadj.reachable.trans (h.mono hle))
    · rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact hr (h1.trans h2.symm)
  obtain ⟨w₁, hw₁⟩ := hc₁.symm.exists_walk_length_eq_dist
  obtain ⟨w₂, hw₂⟩ := hc₂.exists_walk_length_eq_dist
  have ha1 := h₁ a (.refl a)
  have hb1 := h₂ b (.refl b)
  rw [ite_eq_left ha] at ha1
  rw [SimpleGraph.dist_comm] at hb1
  obtain ⟨c, hc, hd₁, hd₂⟩ := exists_between
    ((w₁.mapLe hle).append (.cons hadj (w₂.mapLe hle))) (r := W₂) (s := W₁) (by
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_map, SimpleGraph.Walk.mapLe]
      omega)
  have hc' : G'.Reachable a c := (hc₁.mono hle).trans hc
  refine ⟨c, hpa.symm.trans hc', fun q hq => ?_⟩
  rw [hW]
  have key : ∀ {c₀}, G'.dist c q ≤ G'.dist c c₀ + G'.dist c₀ q ∨ ¬ G'.Reachable a c₀ := by
    intro c₀
    by_cases h0 : G'.Reachable a c₀
    · exact Or.inl ((hc'.symm.trans h0).dist_triangle_left q)
    · exact Or.inr h0
  rcases reachable_sup_edge (hpa.trans hq) with h | ⟨-, h⟩ | ⟨h, -⟩
  · have e1 := h₁ q h
    have e2 := (hc₁.symm.trans h).dist_anti hle
    have e3 := (key (c₀ := c₁)).resolve_right (not_not.2 (hc₁.mono hle))
    rw [SimpleGraph.dist_comm (v := c₁)] at e3
    omega
  · have e1 := h₂ q h
    have e2 := (hc₂.symm.trans h).dist_anti hle
    have e3 := (key (c₀ := c₂)).resolve_right
      (not_not.2 (hadj.reachable.trans (hc₂.mono hle)))
    omega
  · exact absurd h hr

/-- **New edges with an active end** do not break the bound. -/
theorem RadiusLE.of_le (h : RadiusLE G m A) (hle : G ≤ G')
    (hA : ∀ u v, G'.Adj u v → ¬ G.Adj u v → u ∈ A ∨ v ∈ A) : RadiusLE G' m A := by
  classical
  induction G using WellFoundedGT.induction with
  | ind G ih =>
    by_cases heq : G' ≤ G
    · rwa [le_antisymm hle heq] at h
    obtain ⟨u, v, huv, hnot⟩ : ∃ u v, G'.Adj u v ∧ ¬ G.Adj u v := by
      by_contra hno
      push Not at hno
      exact heq fun u v huv => hno u v huv
    wlog hu : u ∈ A generalizing u v
    · exact this v u huv.symm (fun h => hnot h.symm) ((hA u v huv hnot).resolve_left hu)
    have hG1 : (G ⊔ SimpleGraph.edge u v).Adj u v :=
      Or.inr ((SimpleGraph.edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, huv.ne⟩)
    refine ih _ (lt_of_le_of_ne le_sup_left fun h0 => hnot (h0 ▸ hG1))
      (h.sup_edge hu huv.ne) (sup_le hle ?_) fun x y hxy hn => hA x y hxy fun h0 => hn (Or.inl h0)
    intro x y hxy
    rcases (SimpleGraph.edge_adj ..).1 hxy with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
    · exact huv
    · exact huv.symm

end ClusterRadius
