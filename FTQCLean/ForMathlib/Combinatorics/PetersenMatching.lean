/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.EquivFin

/-!
# Petersen's theorem: bridgeless cubic graphs have perfect matchings

**Petersen's theorem** (1891): every finite `3`-regular graph without bridges has a perfect
matching. We deduce it from Tutte's theorem (`SimpleGraph.tutte`). Let `u` be a set of vertices.
For every odd component `K` of `G - u`, the number of edges from `K` to `u` is odd (it has the
parity of `3 #K`) and not `1` (a single such edge would be a bridge), hence at least `3`. Since `u`
receives at most `3 #u` edges, `G - u` has at most `#u` odd components.

## Main results

* `PetersenMatching.three_le_card_cross`: the edge count from an odd component to `u`.
* `PetersenMatching.card_le_of_pairwiseDisjoint`: the counting step.
* `PetersenMatching.exists_isPerfectMatching`: **Petersen's theorem**.
-/

open Finset SimpleGraph

namespace PetersenMatching

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The ordered pairs `(x, y)` with `x ∈ K`, `y ∈ u` and `x ~ y`. -/
def cross (G : SimpleGraph V) [DecidableRel G.Adj] (K u : Finset V) : Finset (V × V) :=
  {p ∈ K ×ˢ u | G.Adj p.1 p.2}

omit [Fintype V] in
/-- The number of ordered adjacent pairs inside a set is even. -/
theorem even_card_inner [Finite V] (K : Finset V) : Even #{p ∈ K ×ˢ K | G.Adj p.1 p.2} := by
  classical
  have := Fintype.ofFinite V
  set A := {p ∈ K ×ˢ K | G.Adj p.1 p.2}
  set e := Fintype.equivFin V
  set A₁ := {p ∈ A | e p.1 < e p.2}
  have hsplit : A = A₁ ∪ A₁.image Prod.swap := by
    ext ⟨x, y⟩
    simp only [A, A₁, mem_union, mem_filter, mem_image, mem_product, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      rcases lt_trichotomy (e x) (e y) with h | h | h
      · exact Or.inl ⟨⟨⟨hx, hy⟩, hxy⟩, h⟩
      · exact absurd (e.injective h) hxy.ne
      · exact Or.inr ⟨y, x, ⟨⟨⟨hy, hx⟩, hxy.symm⟩, h⟩, rfl, rfl⟩
    · rintro (⟨h, -⟩ | ⟨a, b, ⟨⟨⟨ha, hb⟩, hab⟩, -⟩, rfl, rfl⟩)
      · exact h
      · exact ⟨⟨hb, ha⟩, hab.symm⟩
  have hdisj : Disjoint A₁ (A₁.image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [A₁, mem_filter, mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at h1 h2
    obtain ⟨a, b, ⟨-, hab⟩, rfl, rfl⟩ := h2
    exact lt_asymm h1.2 hab
  rw [hsplit, card_union_of_disjoint hdisj, card_image_of_injective _ Prod.swap_injective]
  exact ⟨_, rfl⟩

omit [Fintype V] in
theorem card_pairs (s t : Finset V) :
    #{p ∈ s ×ˢ t | G.Adj p.1 p.2} = ∑ x ∈ s, #{y ∈ t | G.Adj x y} := by
  rw [card_filter, sum_product]
  simp only [card_filter]

/-- The degree sum over a set splits into inner pairs and pairs leaving the set. -/
theorem sum_degree_eq [DecidableEq V] (K : Finset V) :
    ∑ x ∈ K, G.degree x = #{p ∈ K ×ˢ K | G.Adj p.1 p.2} + #{p ∈ K ×ˢ Kᶜ | G.Adj p.1 p.2} := by
  rw [card_pairs, card_pairs, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union,
    union_compl, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

/-- The number of edges from an odd closed set `K` to `u` is odd in a cubic graph. -/
theorem odd_card_cross (hcubic : ∀ v, G.degree v = 3) {K u : Finset V} (hKu : Disjoint K u)
    (hclosed : ∀ x ∈ K, ∀ y, G.Adj x y → y ∉ u → y ∈ K) (hodd : Odd #K) :
    Odd #(cross G K u) := by
  classical
  have hc : {p ∈ K ×ˢ Kᶜ | G.Adj p.1 p.2} = cross G K u := by
    ext ⟨x, y⟩
    simp only [cross, mem_filter, mem_product, mem_compl]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      refine ⟨⟨hx, ?_⟩, hxy⟩
      by_contra hyu
      exact hy (hclosed x hx y hxy hyu)
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      exact ⟨⟨hx, fun hyK => Finset.disjoint_left.1 hKu hyK hy⟩, hxy⟩
  have hsum := sum_degree_eq (G := G) K
  simp only [hcubic, sum_const, smul_eq_mul] at hsum
  rw [hc] at hsum
  have h3 : Odd (#K * 3) := hodd.mul (by decide)
  rw [hsum] at h3
  exact (Nat.odd_add'.1 h3).2 (even_card_inner K)

/-- In a bridgeless cubic graph, at least three edges join an odd closed set `K` to `u`. -/
theorem three_le_card_cross (hcubic : ∀ v, G.degree v = 3)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) {K u : Finset V} (hKu : Disjoint K u)
    (hclosed : ∀ x ∈ K, ∀ y, G.Adj x y → y ∉ u → y ∈ K) (hodd : Odd #K) :
    3 ≤ #(cross G K u) := by
  classical
  have hodd' := odd_card_cross hcubic hKu hclosed hodd
  by_contra hlt
  have h1 : #(cross G K u) = 1 := by
    obtain ⟨k, hk⟩ := hodd'
    omega
  obtain ⟨⟨x, y⟩, hxy⟩ := card_eq_one.1 h1
  have hmem : (x, y) ∈ cross G K u := hxy ▸ mem_singleton_self _
  simp only [cross, mem_filter, mem_product] at hmem
  obtain ⟨⟨hx, hy⟩, hadj⟩ := hmem
  apply hbr s(x, y) hadj
  rw [isBridge_iff]
  rintro ⟨p⟩
  have hyK : y ∉ K := fun h => Finset.disjoint_left.1 hKu h hy
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (K : Set V) hx hyK
  have hdadj := d.adj
  rw [deleteEdges_adj] at hdadj
  have hdu : d.snd ∈ u := by
    by_contra h
    exact hd2 (hclosed _ hd1 _ hdadj.1 h)
  have hc : (d.fst, d.snd) ∈ cross G K u := by
    simp only [cross, mem_filter, mem_product]
    exact ⟨⟨hd1, hdu⟩, hdadj.1⟩
  rw [hxy, mem_singleton, Prod.mk.injEq] at hc
  apply hdadj.2
  rw [Set.mem_singleton_iff, hc.1, hc.2]

/-- The counting step: in a bridgeless cubic graph, a family of pairwise disjoint odd closed
sets avoiding `u` has at most `#u` members. -/
theorem card_le_of_pairwiseDisjoint (hcubic : ∀ v, G.degree v = 3)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) (u : Finset V) (𝒞 : Finset (Finset V))
    (hdisj : ∀ K ∈ 𝒞, ∀ K' ∈ 𝒞, K ≠ K' → Disjoint K K')
    (hK : ∀ K ∈ 𝒞, Disjoint K u ∧ (∀ x ∈ K, ∀ y, G.Adj x y → y ∉ u → y ∈ K) ∧ Odd #K) :
    #𝒞 ≤ #u := by
  classical
  have h1 : #𝒞 * 3 ≤ ∑ K ∈ 𝒞, #(cross G K u) := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun K hK' =>
      three_le_card_cross hcubic hbr (hK K hK').1 (hK K hK').2.1 (hK K hK').2.2
  have h2 : ∑ K ∈ 𝒞, #(cross G K u) = #(𝒞.biUnion (cross G · u)) := by
    rw [card_biUnion]
    intro K hK' K' hK'' hne
    change Disjoint (cross G K u) (cross G K' u)
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h h'
    simp only [cross, mem_filter, mem_product] at h h'
    exact Finset.disjoint_left.1 (hdisj K hK' K' hK'' hne) h.1.1 h'.1.1
  have h3 : #(𝒞.biUnion (cross G · u)) ≤ #{p ∈ u ×ˢ univ | G.Adj p.1 p.2} := by
    refine card_le_card_of_injOn Prod.swap ?_ (Prod.swap_injective.injOn)
    intro p hp
    have hp' : p ∈ 𝒞.biUnion (cross G · u) := hp
    simp only [mem_biUnion, cross, mem_filter, mem_product] at hp'
    obtain ⟨K, -, ⟨-, hu⟩, hadj⟩ := hp'
    have : p.swap ∈ ({p ∈ u ×ˢ univ | G.Adj p.1 p.2} : Finset (V × V)) := by
      simp only [mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap, mem_univ, and_true]
      exact ⟨hu, hadj.symm⟩
    exact this
  have h4 : #{p ∈ u ×ˢ univ | G.Adj p.1 p.2} = #u * 3 := by
    rw [card_pairs]
    simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter] at hcubic
    simp [hcubic]
  omega

/-- The vertex set (in `V`) of a component of `G - u`. -/
noncomputable def compVerts (u : Set V)
    (c : ((⊤ : G.Subgraph).deleteVerts u).coe.ConnectedComponent) : Finset V := by
  classical exact c.supp.toFinset.map (Function.Embedding.subtype _)

theorem mem_compVerts {u : Set V} {c : ((⊤ : G.Subgraph).deleteVerts u).coe.ConnectedComponent}
    {x : V} : x ∈ compVerts u c ↔ ∃ h : x ∉ u, (⟨x, ⟨Set.mem_univ x, h⟩⟩ : _) ∈ c.supp := by
  classical
  simp only [compVerts, mem_map, Set.mem_toFinset, Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨⟨y, hy⟩, hyc, rfl⟩
    exact ⟨hy.2, hyc⟩
  · rintro ⟨h, hc⟩
    exact ⟨_, hc, rfl⟩

theorem card_compVerts (u : Set V)
    (c : ((⊤ : G.Subgraph).deleteVerts u).coe.ConnectedComponent) :
    #(compVerts u c) = c.supp.ncard := by
  classical
  rw [compVerts, card_map, Set.ncard_eq_toFinset_card']

/-- **Petersen's theorem**: every finite `3`-regular graph without bridges has a perfect
matching. -/
theorem exists_isPerfectMatching (hcubic : ∀ v, G.degree v = 3)
    (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) : ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  rw [tutte]
  intro u hviol
  unfold IsTutteViolator at hviol
  set H := ((⊤ : G.Subgraph).deleteVerts u).coe
  set 𝒞 : Finset (Finset V) := H.oddComponents.toFinset.image (compVerts u) with h𝒞
  have hinj : Set.InjOn (compVerts u) H.oddComponents := by
    intro c _ c' _ h
    rw [← ConnectedComponent.supp_inj]
    ext ⟨x, hx⟩
    have hxu : x ∉ u := hx.2
    have key : ∀ d : H.ConnectedComponent, (⟨x, hx⟩ : _) ∈ d.supp ↔ x ∈ compVerts u d := by
      intro d
      rw [mem_compVerts]
      exact ⟨fun h => ⟨hxu, h⟩, fun ⟨_, h⟩ => h⟩
    rw [key, key, h]
  have hcard : #𝒞 = H.oddComponents.ncard := by
    rw [h𝒞, card_image_of_injOn (by rwa [Set.coe_toFinset]), Set.ncard_eq_toFinset_card']
  have hle := card_le_of_pairwiseDisjoint hcubic hbr u.toFinset 𝒞 ?_ ?_
  · rw [hcard, ← Set.ncard_eq_toFinset_card'] at hle
    omega
  · simp only [h𝒞, mem_image, Set.mem_toFinset]
    rintro _ ⟨c, -, rfl⟩ _ ⟨c', -, rfl⟩ hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨hxu, hxc⟩ := mem_compVerts.1 hx
    obtain ⟨_, hxc'⟩ := mem_compVerts.1 hx'
    apply hne
    rw [ConnectedComponent.mem_supp_iff] at hxc hxc'
    rw [← hxc, ← hxc']
  · simp only [h𝒞, mem_image, Set.mem_toFinset]
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx hxu
      obtain ⟨h, -⟩ := mem_compVerts.1 hx
      exact h (Set.mem_toFinset.1 hxu)
    · intro x hx y hxy hyu
      obtain ⟨hxu, hxc⟩ := mem_compVerts.1 hx
      rw [mem_compVerts]
      refine ⟨hyu, ?_⟩
      rw [ConnectedComponent.mem_supp_iff] at hxc ⊢
      rw [← hxc]
      apply ConnectedComponent.sound
      apply Adj.reachable
      change ((⊤ : G.Subgraph).deleteVerts u).Adj y x
      rw [Subgraph.deleteVerts_adj]
      exact ⟨Set.mem_univ _, hyu, Set.mem_univ _, hxu, hxy.symm⟩
    · rw [card_compVerts]
      exact hc

end PetersenMatching
