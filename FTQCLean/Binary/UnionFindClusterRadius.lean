/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFindPhase
import FTQCLean.ForMathlib.Combinatorics.SimpleGraph.Radius
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# The radius of the grown clusters of the union-find decoder

Delfosse–Nickerson (arXiv:1709.06218v3, proof of Theorem 1) bound the size of the grown
clusters by the number `t` of erased edges and the number `s` of edges of the error outside the
erasure. The printed argument bounds a diameter, which does not suffice
(`docs/paper-gaps/dn17_cluster_diameter.tex`). This file bounds the *radius*, in half-edges: in
the subdivided graph of the grown half-edges together with both halves of every edge of the
error, every component has a centre from which every node is at distance at most `t + 2s`
(`exists_center_finalHalves`).

The proof keeps, along the rounds of growth, a centre and a radius `r_C` for every cluster `C`
with `∑_C r_C ≤ t + g`, where `g` counts the half-edges of the error outside the erasure grown
so far (`RadiusBound`). Initially each erased edge is a set of radius one about its midpoint,
and a cluster is a connected union of them (`radiusBound_initHalves`). In a round, an odd
cluster grown by its new half-edges keeps its centre with radius `r_C + 1`, and a new cluster is
a connected union of such sets and of the old clusters it absorbs, of radius at most the sum of
theirs (`SimpleGraph.exists_center_of_pieces`). Every odd cluster grows a half-edge of the
error at one of its own nodes (`exists_ungrown_of_isOdd`), and no new half-edge is grown by two
odd clusters (`reachable_of_mem_grow`, from the phase invariant), so the number of odd clusters
is at most the growth of `g` (`radiusBound_grow`). At the end, the half-edges of the error not
grown are sets of radius one; together with the final clusters they give the bound
`t + g + u ≤ t + 2s`.

Source: N. Delfosse and N. H. Nickerson, *Almost-linear time decoding algorithm for topological
codes*, arXiv:1709.06218v3, proof of Theorem 1. The radius argument is not in the source.
-/

open Finset Peeling SimpleGraph

namespace UnionFind

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop}

/-- The grown half-edges of edges of the error outside the erasure. -/
def grownError (z : E → F2) (ε : Finset E) (H : Finset (E × Bool)) : Finset (E × Bool) :=
  H.filter fun h => z h.1 ≠ 0 ∧ h.1 ∉ ε

variable [DecidableEq V]

open Classical in
/-- **The radius bound** for the clusters of the half-edges `H`, measured in the graph `G`:
every cluster `k` has a centre from which each of its nodes is at distance at most `r k`, and
the radii sum to at most `N`. -/
def RadiusBound (ends : E → V × V) (G : SimpleGraph (V ⊕ E)) (H : Finset (E × Bool))
    (N : ℕ) : Prop :=
  ∃ r : (halfGraph ends H).ConnectedComponent → ℕ,
    (∀ k, ∃ c, ∀ x, (halfGraph ends H).connectedComponentMk x = k →
      G.Reachable c x ∧ G.dist c x ≤ r k) ∧ ∑ k, r k ≤ N

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A neighbour of a vertex within `r` of `c` is within `r + 1` of `c`. -/
theorem reachable_dist_succ {N : Type*} {G : SimpleGraph N} {c x y : N} {r : ℕ}
    (hx : G.Reachable c x ∧ G.dist c x ≤ r) (hxy : G.Adj x y) :
    G.Reachable c y ∧ G.dist c y ≤ r + 1 := by
  refine ⟨hx.1.trans hxy.reachable, ?_⟩
  have := hx.1.dist_triangle_left y
  rw [dist_eq_one_iff_adj.2 hxy] at this
  omega

/-- **The radius bound at the start**: the clusters of the erased edges have radii summing to
at most the number of erased edges. -/
theorem radiusBound_initHalves {G : SimpleGraph (V ⊕ E)} (ε : Finset E)
    (hG : halfGraph ends (initHalves ε) ≤ G) :
    RadiusBound ends G (initHalves ε) #ε := by
  classical
  set Γ := halfGraph ends (initHalves ε)
  refine ⟨fun k => #(ε.filter fun e => Γ.connectedComponentMk (.inr e) = k), fun k => ?_, ?_⟩
  · refine ConnectedComponent.ind (fun q => ?_) k
    obtain ⟨c, hc⟩ := exists_center_of_pieces (G := G) (Γ := Γ)
      (ε.filter fun e => Γ.connectedComponentMk (.inr e) = Γ.connectedComponentMk q)
      (fun e y => y = .inr e ∨ Γ.Adj (.inr e) y) (fun e => .inr e) (fun _ => 1)
      (fun e _ y hy => by
        rcases hy with rfl | hy
        · exact ⟨Reachable.refl _, by simp⟩
        · exact reachable_dist_succ ⟨Reachable.refl _, by simp⟩ (hG hy)) q
      (fun x y hx hxy => by
        obtain ⟨h, hh, hends⟩ := hxy
        have he : h.1 ∈ ε := (Finset.mem_product.1 hh).1
        have hadj : Γ.Adj (.inl (endOf ends h)) (.inr h.1) := adj_of_mem hh
        have hy : Γ.Reachable q y := hx.trans ⟨SimpleGraph.Walk.cons ⟨h, hh, hends⟩ .nil⟩
        refine ⟨h.1, Finset.mem_filter.2 ⟨he, ?_⟩, ?_⟩
        · rcases hends with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact ConnectedComponent.sound hy.symm
          · exact ConnectedComponent.sound hx.symm
        · rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inr hadj.symm, Or.inl rfl⟩
          · exact ⟨Or.inl rfl, Or.inr hadj.symm⟩)
    refine ⟨c, fun x hx => ?_⟩
    have := hc x (ConnectedComponent.exact hx).symm
    rwa [Finset.sum_const, smul_eq_mul, mul_one] at this
  · exact (Finset.card_eq_sum_card_fiberwise (f := fun e => Γ.connectedComponentMk (.inr e))
      (t := univ) fun _ _ => mem_univ _).symm.le

variable [DecidablePred O]

/-- **A round of growth keeps the radius bound.** Under the phase invariant, if the clusters of
`H` have radii summing to at most `#ε + #(grownError z ε H)`, so do the clusters after one round
of growth, with the grown half-edges of the next round. -/
theorem radiusBound_grow {G : SimpleGraph (V ⊕ E)} {z : E → F2} {σ : V → F2}
    (hσ : relBd ends O z = σ) {ε : Finset E} {H : Finset (E × Bool)}
    (hP : TipPhaseInv ends O σ H) (hH0 : initHalves ε ⊆ H)
    (hG : halfGraph ends (grow ends O σ H) ≤ G)
    (hR : RadiusBound ends G H (#ε + #(grownError z ε H))) :
    RadiusBound ends G (grow ends O σ H) (#ε + #(grownError z ε (grow ends O σ H))) := by
  classical
  set H' := grow ends O σ H
  have hsub : H ⊆ H' := subset_grow σ H
  have hle : halfGraph ends H ≤ halfGraph ends H' := halfGraph_mono hsub
  set φ := Hom.ofLE hle
  set odd : (halfGraph ends H).ConnectedComponent → Prop :=
    fun k => ∃ p, (halfGraph ends H).connectedComponentMk p = k ∧ IsOdd ends O H σ p
  obtain ⟨r, hr, hsum⟩ := hR
  choose cen hcen using hr
  refine ⟨fun K => ∑ k ∈ univ.filter (fun k => k.map φ = K),
    (r k + if odd k then 1 else 0), fun K => ?_, ?_⟩
  · refine ConnectedComponent.ind (fun q => ?_) K
    obtain ⟨c, hc⟩ := exists_center_of_pieces (G := G) (Γ := halfGraph ends H')
      (univ.filter fun k => k.map φ = (halfGraph ends H').connectedComponentMk q)
      (fun k y => (halfGraph ends H).connectedComponentMk y = k ∨
        (odd k ∧ ∃ x, (halfGraph ends H).connectedComponentMk x = k ∧
          (halfGraph ends H').Adj x y))
      cen (fun k => r k + if odd k then 1 else 0)
      (fun k _ y hy => by
        rcases hy with hy | ⟨hodd, x, hx, hxy⟩
        · obtain ⟨h1, h2⟩ := hcen k y hy
          exact ⟨h1, h2.trans (Nat.le_add_right _ _)⟩
        · simp only [hodd, ite_true]
          exact reachable_dist_succ (hcen k x hx) (hG hxy)) q
      (fun x y hx hxy => by
        have hy : (halfGraph ends H').Reachable q y := hx.trans hxy.reachable
        rcases adj_grow_reachable hxy with h | ⟨h, -, p, hp, hpr, hends⟩
        · refine ⟨(halfGraph ends H).connectedComponentMk x,
            Finset.mem_filter.2 ⟨mem_univ _, ?_⟩,
            Or.inl rfl, Or.inl (ConnectedComponent.connectedComponentMk_eq_of_adj h).symm⟩
          rw [ConnectedComponent.map_mk]
          exact ConnectedComponent.sound hx.symm
        · have hpxy : (halfGraph ends H).Reachable p x ∨ (halfGraph ends H).Reachable p y := by
            rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpr with hpr | hpr <;>
              first | exact Or.inl hpr | exact Or.inr hpr
          have hodd : odd ((halfGraph ends H).connectedComponentMk p) := ⟨p, rfl, hp⟩
          rcases hpxy with hpx | hpy
          · refine ⟨(halfGraph ends H).connectedComponentMk p,
              Finset.mem_filter.2 ⟨mem_univ _, ?_⟩,
              Or.inl (ConnectedComponent.sound hpx.symm),
              Or.inr ⟨hodd, x, ConnectedComponent.sound hpx.symm, hxy⟩⟩
            rw [ConnectedComponent.map_mk]
            exact ConnectedComponent.sound ((hpx.mono hle).trans hx.symm)
          · refine ⟨(halfGraph ends H).connectedComponentMk p,
              Finset.mem_filter.2 ⟨mem_univ _, ?_⟩,
              Or.inr ⟨hodd, y, ConnectedComponent.sound hpy.symm, hxy.symm⟩,
              Or.inl (ConnectedComponent.sound hpy.symm)⟩
            rw [ConnectedComponent.map_mk]
            exact ConnectedComponent.sound ((hpy.mono hle).trans hy.symm))
    exact ⟨c, fun x hx => hc x (ConnectedComponent.exact hx).symm⟩
  · beta_reduce
    rw [Finset.sum_fiberwise univ (fun k => k.map φ)
      (fun k => r k + if odd k then 1 else 0), Finset.sum_add_distrib, Finset.sum_boole,
      Nat.cast_id]
    -- each odd cluster grows its own new half-edge of the error
    have hnew : ∀ k, odd k → ∃ h, h ∈ grownError z ε H' \ grownError z ε H ∧
        ∃ p, (halfGraph ends H).connectedComponentMk p = k ∧ IsOdd ends O H σ p ∧ h ∉ H ∧
          ((halfGraph ends H).Reachable p (.inl (endOf ends h)) ∨
            (halfGraph ends H).Reachable p (.inr h.1)) := by
      rintro k ⟨p, rfl, hp⟩
      obtain ⟨h, hz, hh, hinc⟩ := exists_ungrown_of_isOdd hσ hp
      have hε : h.1 ∉ ε := fun he =>
        hh (hH0 (Finset.mem_product.2 ⟨he, mem_univ _⟩))
      refine ⟨h, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2
        ⟨mem_grow_iff.2 (Or.inr ⟨p, hp, hinc⟩), hz, hε⟩,
          fun hm => hh (Finset.mem_filter.1 hm).1⟩, p, rfl, hp, hh, hinc⟩
    choose f hf hfp using hnew
    have hcard : #{k | odd k} ≤ #(grownError z ε H' \ grownError z ε H) := by
      rw [← Finset.card_attach]
      refine Finset.card_le_card_of_injOn (fun k => f k.val (Finset.mem_filter.1 k.property).2)
        (fun k _ => hf _ _) ?_
      intro k₁ _ k₂ _ heq
      obtain ⟨p₁, hk₁, hp₁, hh₁, hinc₁⟩ := hfp k₁.val (Finset.mem_filter.1 k₁.property).2
      obtain ⟨p₂, hk₂, hp₂, -, hinc₂⟩ := hfp k₂.val (Finset.mem_filter.1 k₂.property).2
      simp only at heq
      rw [heq] at hh₁ hinc₁
      exact Subtype.ext (hk₁.symm.trans ((ConnectedComponent.sound
        (reachable_of_mem_grow hP hh₁ hp₁ hp₂ hinc₁ hinc₂)).trans hk₂))
    have hss : grownError z ε H ⊆ grownError z ε H' := Finset.filter_subset_filter _ hsub
    have hc1 := Finset.card_sdiff_of_subset hss
    have hc2 := Finset.card_le_card hss
    omega

omit [DecidableEq V] [DecidablePred O] in
/-- The erased half-edges are grown after any number of rounds. -/
theorem initHalves_subset_iterate (σ : V → F2) (ε : Finset E) (n : ℕ) :
    initHalves ε ⊆ (grow ends O σ)^[n] (initHalves ε) := by
  induction n with
  | zero => exact subset_refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_grow σ _)

/-- **The radius bound after any number of rounds**, measured in any graph containing the
grown half-edges. -/
theorem radiusBound_iterate {G : SimpleGraph (V ⊕ E)} {z : E → F2} {σ : V → F2}
    (hσ : relBd ends O z = σ) (ε : Finset E) (n : ℕ)
    (hG : halfGraph ends ((grow ends O σ)^[n] (initHalves ε)) ≤ G) :
    RadiusBound ends G ((grow ends O σ)^[n] (initHalves ε))
      (#ε + #(grownError z ε ((grow ends O σ)^[n] (initHalves ε)))) := by
  induction n with
  | zero =>
    obtain ⟨r, hr, hsum⟩ := radiusBound_initHalves ε hG
    exact ⟨r, hr, hsum.trans (Nat.le_add_right _ _)⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hG ⊢
    have hle := halfGraph_mono (ends := ends)
      (subset_grow (ends := ends) (O := O) σ ((grow ends O σ)^[n] (initHalves ε)))
    exact radiusBound_grow hσ (tipPhaseInv_iterate σ ε n) (initHalves_subset_iterate σ ε n) hG
      (ih (hle.trans hG))

/-- **Every component of the grown half-edges together with the error has radius at most
`t + 2s`.** Let `D` consist of the half-edges grown by the union-find decoder from the erasure
`ε` and the syndrome of `z`, and of both halves of every edge of the support of `z`. In the
subdivided graph of `D`, every node `q` has a centre from which every node of its component is
at distance at most `|ε| + 2 s`, where `s` is the number of edges of the error outside `ε`. -/
theorem exists_center_finalHalves (z : E → F2) (ε : Finset E) (q : V ⊕ E) :
    ∃ c, ∀ x, (halfGraph ends (finalHalves ends O (relBd ends O z) ε ∪
        (univ.filter (z · ≠ 0)) ×ˢ univ)).Reachable q x →
      (halfGraph ends (finalHalves ends O (relBd ends O z) ε ∪
        (univ.filter (z · ≠ 0)) ×ˢ univ)).Reachable c x ∧
      (halfGraph ends (finalHalves ends O (relBd ends O z) ε ∪
        (univ.filter (z · ≠ 0)) ×ˢ univ)).dist c x ≤
        #ε + 2 * #(univ.filter (z · ≠ 0) \ ε) := by
  classical
  set Hf := finalHalves ends O (relBd ends O z) ε
  set Z : Finset (E × Bool) := (univ.filter (z · ≠ 0)) ×ˢ univ
  set G := halfGraph ends (Hf ∪ Z)
  have hG : (halfGraph ends Hf) ≤ G := halfGraph_mono Finset.subset_union_left
  have hRB : RadiusBound ends G Hf (#ε + #(grownError z ε Hf)) :=
    radiusBound_iterate (z := z) rfl ε (Fintype.card (E × Bool)) hG
  obtain ⟨r, hr, hsum⟩ := hRB
  choose cen hcen using hr
  set Zu := Z \ Hf
  have hZu : ∀ h ∈ Zu, G.Adj (.inr h.1) (.inl (endOf ends h)) := fun h hh =>
    (adj_of_mem (Finset.mem_union_right _ (Finset.mem_sdiff.1 hh).1)).symm
  obtain ⟨c, hc⟩ := exists_center_of_pieces (G := G) (Γ := G)
    (univ : Finset ((halfGraph ends Hf).ConnectedComponent ⊕ (E × Bool)))
    (fun i y => match i with
      | .inl k => (halfGraph ends Hf).connectedComponentMk y = k
      | .inr h => h ∈ Zu ∧ (y = .inl (endOf ends h) ∨ y = .inr h.1))
    (fun i => match i with
      | .inl k => cen k
      | .inr h => .inr h.1)
    (fun i => match i with
      | .inl k => r k
      | .inr h => if h ∈ Zu then 1 else 0)
    (fun i _ y hy => by
      rcases i with k | h
      · exact hcen k y hy
      · obtain ⟨hh, rfl | rfl⟩ := hy
        · simp only [hh, ite_true]
          exact reachable_dist_succ ⟨Reachable.refl _, by simp⟩ (hZu h hh)
        · exact ⟨Reachable.refl _, by simp⟩) q
    (fun x y _ hxy => by
      obtain ⟨h, hh, hends⟩ := hxy
      by_cases hHf : h ∈ Hf
      · have hadj : (halfGraph ends Hf).Adj x y := ⟨h, hHf, hends⟩
        exact ⟨.inl ((halfGraph ends Hf).connectedComponentMk x), mem_univ _, rfl,
          (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm⟩
      · have hZ : h ∈ Zu := Finset.mem_sdiff.2
          ⟨(Finset.mem_union.1 hh).resolve_left hHf, hHf⟩
        refine ⟨.inr h, mem_univ _, ?_⟩
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨hZ, Or.inl rfl⟩, ⟨hZ, Or.inr rfl⟩⟩
        · exact ⟨⟨hZ, Or.inr rfl⟩, ⟨hZ, Or.inl rfl⟩⟩)
  refine ⟨c, fun x hx => ⟨(hc x hx).1, (hc x hx).2.trans ?_⟩⟩
  simp only [Fintype.sum_sum_type]
  rw [Finset.sum_boole, Nat.cast_id]
  -- the grown and the ungrown half-edges of the error outside the erasure
  have hH0 : initHalves ε ⊆ Hf := initHalves_subset_finalHalves _ ε
  have hX : grownError z ε Hf ∪ Zu ⊆
      (univ.filter (z · ≠ 0) \ ε) ×ˢ (univ : Finset Bool) := by
    intro h hh
    rcases Finset.mem_union.1 hh with hh | hh
    · obtain ⟨-, hz, hε⟩ := Finset.mem_filter.1 hh
      simp [hz, hε]
    · obtain ⟨hZ, hHf⟩ := Finset.mem_sdiff.1 hh
      have hz : z h.1 ≠ 0 := by simpa [Z] using hZ
      have hε : h.1 ∉ ε := fun he => hHf (hH0 (Finset.mem_product.2 ⟨he, mem_univ _⟩))
      simp [hz, hε]
  have hdisj : Disjoint (grownError z ε Hf) Zu := by
    rw [Finset.disjoint_left]
    intro h hh hh'
    exact (Finset.mem_sdiff.1 hh').2 (Finset.mem_filter.1 hh).1
  have hcard := Finset.card_le_card hX
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_univ,
    Fintype.card_bool] at hcard
  have hZu : #(univ.filter fun h => h ∈ Zu) = #Zu := by
    congr 1
    ext h
    simp
  rw [hZu]
  omega

end UnionFind
