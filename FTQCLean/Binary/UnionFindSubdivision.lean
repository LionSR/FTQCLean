/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.UnionFind
import FTQCLean.Binary.CycleGeneration

/-!
# Relative cycles through the subdivided graph

The union-find decoder grows clusters by half-edges, so their radius is naturally measured in
the subdivided graph (`UnionFind.halfGraph`), whose nodes are the vertices and the midpoints of
the edges and whose links are the half-edges. This file transfers a radius bound in that graph
to the statement that every relative cycle supported in the cluster is a stabilizer.

A relative cycle `w` of the graph gives the relative cycle of the subdivision that takes the
value `w e` on both halves of `e`; it has weight `2 |w|`. Conversely, a relative cycle of the
subdivision takes equal values on the two halves of every edge, the midpoints carrying a check.
So if every relative cycle of weight below `d` lies in `S`, every relative cycle of the
subdivision of weight below `2 d` lies in the preimage of `S`. The metric form of the
fundamental-cycle argument (`Peeling.mem_of_dist`), applied in the subdivision with `2 d`, needs
for each link `{x, y}` that `dist(c, x) + dist(c, y) + 1 < 2 d`; since the subdivision is
bipartite between vertices and midpoints, the two distances have different parities, so a
radius `ρ < d` suffices (`mem_of_center_halves`). Midpoints may be centres: this is what makes
the bound sharp, for instance on an erased path of `d - 1` edges.

Source: the fundamental-cycle argument is standard; this transfer completes the proof of
Theorem 1 of N. Delfosse and N. H. Nickerson, arXiv:1709.06218v3, by a route not in the source
(`docs/paper-gaps/dn17_cluster_diameter.tex`).
-/

open Finset Peeling

namespace UnionFind

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → V × V} {O : V → Prop} [DecidablePred O]

/-- The **ends of the subdivided graph**: the half-edge `h` joins the vertex `endOf ends h` to
the midpoint of its edge. -/
def subEnds (ends : E → V × V) (h : E × Bool) : (V ⊕ E) × (V ⊕ E) :=
  (.inl (endOf ends h), .inr h.1)

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The graph of a set of half-edges, with the ends `subEnds`, is the subdivided graph. -/
theorem graph_subEnds (D : Finset (E × Bool)) :
    LabelledCycles.graph (subEnds ends) D = halfGraph ends D := by
  ext x y
  simp only [LabelledCycles.graph, LabelledCycles.footprint, subEnds, halfGraph, Sym2.eq_iff]
  constructor
  · rintro ⟨-, h, hh, hxy⟩
    exact ⟨h, hh, by tauto⟩
  · rintro ⟨h, hh, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨Sum.inl_ne_inr, h, hh, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨Sum.inr_ne_inl, h, hh, Or.inr ⟨rfl, rfl⟩⟩

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A link of the subdivided graph joins a vertex and a midpoint. -/
theorem isLeft_eq_not_of_adj {D : Finset (E × Bool)} {x y : V ⊕ E}
    (hxy : (halfGraph ends D).Adj x y) : x.isLeft = !y.isLeft := by
  obtain ⟨h, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hxy <;> rfl

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- **The subdivided graph is bipartite**: a walk has even length iff it joins two vertices or
two midpoints. -/
theorem length_mod_two {D : Finset (E × Bool)} {x y : V ⊕ E}
    (p : (halfGraph ends D).Walk x y) :
    p.length % 2 = if x.isLeft = y.isLeft then 0 else 1 := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    rw [SimpleGraph.Walk.length_cons, isLeft_eq_not_of_adj hadj]
    revert ih
    cases Sum.isLeft _ <;> cases Sum.isLeft _ <;> simp <;> omega

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The distance in the subdivided graph has the parity of the sides of its ends. -/
theorem dist_mod_two {D : Finset (E × Bool)} {x y : V ⊕ E}
    (hxy : (halfGraph ends D).Reachable x y) :
    (halfGraph ends D).dist x y % 2 = if x.isLeft = y.isLeft then 0 else 1 := by
  obtain ⟨p, hp⟩ := hxy.exists_walk_length_eq_dist
  rw [← hp, length_mod_two]

variable [DecidablePred (Sum.elim O fun _ : E => False)]

omit [DecidablePred O] in
/-- The relative boundary of the subdivision at a midpoint is the sum of the values on the two
halves of its edge. -/
theorem relBd_subEnds_inr (w : E × Bool → F2) (e : E) :
    relBd (subEnds ends) (Sum.elim O fun _ => False) w (.inr e) = w (e, false) + w (e, true) := by
  rw [relBd_apply]
  simp only [Sum.elim_inr, ↓reduceIte]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
  · simp [EndpointPairing.mark, subEnds]
    ring
  · intro b _ hb
    simp [EndpointPairing.mark, subEnds, hb]
  · intro h
    exact absurd (mem_univ e) h

/-- The relative boundary at a vertex of the doubled vector of `w` is the relative boundary of
`w`. -/
theorem relBd_subEnds_inl (w : E → F2) (v : V) :
    relBd (subEnds ends) (Sum.elim O fun _ => False) (fun h => w h.1) (.inl v) =
      relBd ends O w v := by
  rw [relBd_apply, relBd_apply]
  by_cases hv : O v
  · simp [hv]
  · simp only [Sum.elim_inl, hv, ↓reduceIte]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [EndpointPairing.mark, subEnds, endOf, Pi.single_apply, mul_add]
    ring

omit [DecidableEq V] [DecidableEq E] [DecidablePred O]
  [DecidablePred (Sum.elim O fun _ : E => False)] in
/-- The doubled vector has twice the weight. -/
theorem hammingNorm_double (w : E → F2) :
    hammingNorm (fun h : E × Bool => w h.1) = 2 * hammingNorm w := by
  unfold hammingNorm
  have : (univ.filter fun h : E × Bool => w h.1 ≠ 0) =
      (univ.filter fun e => w e ≠ 0) ×ˢ (univ : Finset Bool) := by
    ext h
    simp
  rw [this, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

omit [DecidableEq E] [DecidablePred (Sum.elim O fun _ : E => False)] in
/-- **Correction from a radius bound in the subdivided graph.** Let every relative cycle of
weight below `d` lie in `S`. Let `D` be a set of half-edges such that every node `q` has a
centre from which every node of its component in the subdivided graph of `D` is at distance at
most `ρ < d`. Then every relative cycle `w` both of whose halves lie in `D` on every edge of its
support lies in `S`. -/
theorem mem_of_center_halves [Finite V] {S : Submodule F2 (E → F2)} {d : ℕ}
    (hd : ∀ w, relBd ends O w = 0 → hammingNorm w < d → w ∈ S) (D : Finset (E × Bool))
    {ρ : ℕ} (hρ : ρ < d)
    (hcen : ∀ q, ∃ c, ∀ x, (halfGraph ends D).Reachable q x →
      (halfGraph ends D).Reachable c x ∧ (halfGraph ends D).dist c x ≤ ρ)
    {w : E → F2} (hw : ∀ e, w e ≠ 0 → (e, false) ∈ D ∧ (e, true) ∈ D)
    (hw0 : relBd ends O w = 0) : w ∈ S := by
  classical
  have := Fintype.ofFinite V
  set φ : (E × Bool → F2) →ₗ[F2] (E → F2) := LinearMap.funLeft F2 F2 fun e => (e, false)
  choose cen hcen using hcen
  have hrep : ∀ x, (halfGraph ends D).Reachable
      (Quot.out ((halfGraph ends D).connectedComponentMk x)) x := fun x =>
    SimpleGraph.ConnectedComponent.exact (Quot.out_eq ((halfGraph ends D).connectedComponentMk x))
  set c : V ⊕ E → V ⊕ E := fun x => cen (Quot.out ((halfGraph ends D).connectedComponentMk x))
  have hcd : ∀ x, (halfGraph ends D).Reachable (c x) x ∧
      (halfGraph ends D).dist (c x) x ≤ ρ := fun x => hcen _ x (hrep x)
  have hcadj : ∀ x y, (halfGraph ends D).Adj x y → c x = c y := fun x y hxy => by
    simp only [c, SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hxy]
  -- relative cycles of the subdivision of weight below `2 d` lie in the preimage of `S`
  have hd' : ∀ w' : E × Bool → F2, relBd (subEnds ends) (Sum.elim O fun _ => False) w' = 0 →
      hammingNorm w' < 2 * d → w' ∈ S.comap φ := by
    intro w' hw'0 hw'd
    have hmid : ∀ e, w' (e, true) = w' (e, false) := by
      intro e
      have h := congrFun hw'0 (.inr e)
      rw [relBd_subEnds_inr] at h
      have key : ∀ a b : F2, a + b = 0 → b = a := by decide
      exact key _ _ h
    have hdouble : w' = fun h => φ w' h.1 := by
      funext ⟨e, b⟩
      cases b
      · rfl
      · exact hmid e
    have hφ0 : relBd ends O (φ w') = 0 := by
      funext v
      rw [← relBd_subEnds_inl, ← hdouble, hw'0]
      rfl
    have hφd : hammingNorm (φ w') < d := by
      rw [hdouble, hammingNorm_double] at hw'd
      omega
    exact hd _ hφ0 hφd
  have hmem : (fun h : E × Bool => w h.1) ∈ S.comap φ := by
    refine mem_of_dist (ends := subEnds ends) (O := Sum.elim O fun _ => False) hd' c
      (fun x => by rw [graph_subEnds]; exact (hcd x).1)
      (fun f hf => hcadj _ _ (adj_of_mem hf)) (fun f hf => ?_) (fun o o' _ _ _ => ?_) ?_ ?_
    · rw [graph_subEnds]
      change (halfGraph ends D).dist (c (.inl (endOf ends f))) (.inl (endOf ends f)) +
        (halfGraph ends D).dist (c (.inr f.1)) (.inr f.1) + 1 < 2 * d
      rw [← hcadj _ _ (adj_of_mem hf)]
      have h1 := hcd (.inl (endOf ends f))
      have h2 := hcd (.inr f.1)
      rw [← hcadj _ _ (adj_of_mem hf)] at h2
      have p1 := dist_mod_two h1.1
      have p2 := dist_mod_two h2.1
      revert p1 p2
      cases Sum.isLeft (c (.inl (endOf ends f))) <;> simp <;> omega
    · rw [graph_subEnds]
      have h1 := (hcd o).2
      have h2 := (hcd o').2
      omega
    · intro h hh
      by_contra hne
      obtain ⟨h1, h2⟩ := hw h.1 hne
      obtain ⟨e, b⟩ := h
      cases b
      · exact hh h1
      · exact hh h2
    · funext x
      rcases x with v | e
      · rw [relBd_subEnds_inl, hw0]
        rfl
      · rw [relBd_subEnds_inr, F2.add_self]
        rfl
  exact hmem

end UnionFind
