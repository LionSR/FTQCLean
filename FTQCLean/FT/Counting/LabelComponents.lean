/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.WindowedRecovery
import FTQCLean.ForMathlib.Combinatorics.ConnectedSetCount

/-!
# Connected components of label sets and their time span

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §6.2: the overlapping recovery method
commits the connected components of a minimal chain `E'` that lie in the older half of a window
and carries the others. This file supplies the graph-theoretic part, on an arbitrary graph and
then on the *label graph* of a decoding graph, in which two labels are adjacent when they share
an end.

* `SimpleGraph.compIn`: the connected component of a vertex inside a finite set, with
  `isConnectedFinset_compIn`, `compIn_isolated`, and `disjoint_compIn_of_ne`.
* `SimpleGraph.reachSet`: the union of the components of `S` that meet `K`.
* `SimpleGraph.card_le_of_saturated`: an inequality `|C| ≤ c |C ∩ F|` on every component of a
  union of components holds on the union.
* `SimpleGraph.IsConnectedFinset.of_star`: a set whose every point lies in a connected subset
  meeting one connected core is connected.
* `SimpleGraph.abs_sub_lt_card_of_isConnectedFinset`: **time span.** If a function changes by at
  most one along every edge, it varies by less than `|C|` over a connected set `C`.
* `LabelledCycles.labelGraph`, `LabelledCycles.labelGraph_degree_le`: the label graph; it has
  degree at most `2 D` when every vertex meets at most `D + 1` labels.
* `LabelledCycles.marks_of_saturated`: a union of components of `S` has the parities of `S` at
  the vertices it meets, and zero parities elsewhere.
-/

open Finset
open scoped symmDiff

namespace SimpleGraph

variable {V : Type*}

/-! ### Components inside a finite set -/

open Classical in
/-- The connected component of `u` inside the induced subgraph `G.induce S` (empty when
`u ∉ S`). -/
noncomputable def compIn (G : SimpleGraph V) (S : Finset V) (u : V) : Finset V :=
  S.filter fun v => ∃ hu : u ∈ S, ∃ hv : v ∈ S, (G.induce (S : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩

theorem mem_compIn {G : SimpleGraph V} {S : Finset V} {u v : V} :
    v ∈ G.compIn S u ↔
      ∃ hu : u ∈ S, ∃ hv : v ∈ S, (G.induce (S : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  simp only [compIn, mem_filter]
  exact ⟨fun h => h.2, fun ⟨hu, hv, hr⟩ => ⟨hv, hu, hv, hr⟩⟩

theorem self_mem_compIn {G : SimpleGraph V} {S : Finset V} {u : V} (hu : u ∈ S) :
    u ∈ G.compIn S u :=
  mem_compIn.2 ⟨hu, hu, Reachable.refl _⟩

theorem compIn_subset (G : SimpleGraph V) (S : Finset V) (u : V) : G.compIn S u ⊆ S := by
  classical
  exact filter_subset _ _

theorem compIn_eq_of_mem {G : SimpleGraph V} {S : Finset V} {u v : V}
    (hv : v ∈ G.compIn S u) : G.compIn S v = G.compIn S u := by
  obtain ⟨huS, hvS, huv⟩ := mem_compIn.1 hv
  ext w
  simp only [mem_compIn]
  constructor
  · rintro ⟨_, hwS, hvw⟩
    exact ⟨huS, hwS, huv.trans hvw⟩
  · rintro ⟨_, hwS, huw⟩
    exact ⟨hvS, hwS, huv.symm.trans huw⟩

theorem disjoint_compIn_of_ne {G : SimpleGraph V} {S : Finset V} {u₁ u₂ : V}
    (hne : G.compIn S u₁ ≠ G.compIn S u₂) : Disjoint (G.compIn S u₁) (G.compIn S u₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  exact hne ((compIn_eq_of_mem hw₁).symm.trans (compIn_eq_of_mem hw₂))

/-- A component is isolated in `S`: a vertex of `S` adjacent to it belongs to it. -/
theorem compIn_isolated {G : SimpleGraph V} {S : Finset V} {u x y : V}
    (hx : x ∈ G.compIn S u) (hy : y ∈ S) (hadj : G.Adj x y) : y ∈ G.compIn S u := by
  obtain ⟨huS, hxS, hux⟩ := mem_compIn.1 hx
  have hadj' : (G.induce (S : Set V)).Adj ⟨x, hxS⟩ ⟨y, hy⟩ := hadj
  exact mem_compIn.2 ⟨huS, hy, hux.trans hadj'.reachable⟩

/-- Reachability in an induced subgraph persists in a larger induced subgraph. -/
theorem Reachable.induce_mono {G : SimpleGraph V} {A B : Set V} (hAB : A ⊆ B) {a b : V}
    {ha : a ∈ A} {hb : b ∈ A} (h : (G.induce A).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    (G.induce B).Reachable ⟨a, hAB ha⟩ ⟨b, hAB hb⟩ :=
  h.map (G.induceHomOfLE hAB).toHom

private theorem reachable_induce_compIn {G : SimpleGraph V} {S : Finset V}
    {u : V} (hu : u ∈ S) {a b : (S : Set V)}
    (ha : (G.induce (S : Set V)).Reachable ⟨u, hu⟩ a)
    (W : (G.induce (S : Set V)).Walk a b) :
    (G.induce (G.compIn S u : Set V)).Reachable
      ⟨a.val, mem_compIn.2 ⟨hu, a.property, ha⟩⟩
      ⟨b.val, mem_compIn.2 ⟨hu, b.property, ha.trans ⟨W⟩⟩⟩ := by
  induction W with
  | nil => exact Reachable.refl _
  | @cons x y z hxy W' ih =>
    have hy : (G.induce (S : Set V)).Reachable ⟨u, hu⟩ y := ha.trans hxy.reachable
    have hstep : (G.induce (G.compIn S u : Set V)).Adj
        ⟨x.val, mem_compIn.2 ⟨hu, x.property, ha⟩⟩ ⟨y.val, mem_compIn.2 ⟨hu, y.property, hy⟩⟩ := hxy
    exact hstep.reachable.trans (ih hy)

/-- The component of a vertex of `S` is connected. -/
theorem isConnectedFinset_compIn {G : SimpleGraph V} {S : Finset V} {u : V} (hu : u ∈ S) :
    G.IsConnectedFinset (G.compIn S u) := by
  have : Nonempty (G.compIn S u : Set V) := ⟨⟨u, self_mem_compIn hu⟩⟩
  refine Connected.mk fun a b => ?_
  obtain ⟨_, haS, ⟨Wa⟩⟩ := mem_compIn.1 a.property
  obtain ⟨_, hbS, ⟨Wb⟩⟩ := mem_compIn.1 b.property
  have hra := reachable_induce_compIn hu (Reachable.refl (⟨u, hu⟩ : (S : Set V))) Wa
  have hrb := reachable_induce_compIn hu (Reachable.refl (⟨u, hu⟩ : (S : Set V))) Wb
  exact hra.symm.trans hrb

/-- A connected subset of `S` containing `u` lies in the component of `u`. -/
theorem subset_compIn_of_isConnectedFinset {G : SimpleGraph V} {S Y : Finset V} {u : V}
    (hYS : Y ⊆ S) (hY : G.IsConnectedFinset Y) (hu : u ∈ Y) : Y ⊆ G.compIn S u := by
  intro y hy
  have h := (hY.preconnected ⟨u, hu⟩ ⟨y, hy⟩).induce_mono (B := (S : Set V))
    (fun x hx => hYS hx)
  exact mem_compIn.2 ⟨hYS hu, hYS hy, h⟩

/-! ### Unions of components -/

open Classical in
/-- The union of the components of `S` that meet `K`. -/
noncomputable def reachSet [DecidableEq V] (G : SimpleGraph V) (S K : Finset V) : Finset V :=
  S.filter fun u => (G.compIn S u ∩ K).Nonempty

theorem mem_reachSet [DecidableEq V] {G : SimpleGraph V} {S K : Finset V} {u : V} :
    u ∈ G.reachSet S K ↔ u ∈ S ∧ (G.compIn S u ∩ K).Nonempty := by
  classical
  simp [reachSet]

theorem reachSet_subset [DecidableEq V] (G : SimpleGraph V) (S K : Finset V) :
    G.reachSet S K ⊆ S := by
  classical
  exact filter_subset _ _

/-- The union of the components meeting `K` is a union of components. -/
theorem compIn_subset_reachSet [DecidableEq V] {G : SimpleGraph V} {S K : Finset V} {u : V}
    (hu : u ∈ G.reachSet S K) : G.compIn S u ⊆ G.reachSet S K := by
  intro v hv
  obtain ⟨huS, hK⟩ := mem_reachSet.1 hu
  exact mem_reachSet.2 ⟨G.compIn_subset S u hv, by rwa [compIn_eq_of_mem hv]⟩

/-- On `K`, the set `S` and the union of its components meeting `K` agree. -/
theorem reachSet_inter (G : SimpleGraph V) [DecidableEq V] (S K : Finset V) :
    G.reachSet S K ∩ K = S ∩ K := by
  ext u
  simp only [mem_inter, mem_reachSet]
  constructor
  · rintro ⟨⟨h, -⟩, hk⟩
    exact ⟨h, hk⟩
  · rintro ⟨h, hk⟩
    exact ⟨⟨h, u, mem_inter.2 ⟨self_mem_compIn h, hk⟩⟩, hk⟩

/-- **Components add up.** If `T` is a union of components of `S` and each of its components
`C` satisfies `|C| ≤ c |C ∩ F|`, then `|T| ≤ c |T ∩ F|`. -/
theorem card_le_of_saturated (G : SimpleGraph V) [DecidableEq V] {S T F : Finset V} {c : ℕ}
    (hT : ∀ u ∈ T, G.compIn S u ⊆ T) (hTS : T ⊆ S)
    (hC : ∀ u ∈ T, (G.compIn S u).card ≤ c * (G.compIn S u ∩ F).card) :
    T.card ≤ c * (T ∩ F).card := by
  classical
  set 𝒞 := T.image (G.compIn S)
  have hpd : (𝒞 : Set (Finset V)).PairwiseDisjoint id := fun A hA B hB hne => by
    obtain ⟨u, -, rfl⟩ := mem_image.1 hA
    obtain ⟨v, -, rfl⟩ := mem_image.1 hB
    exact disjoint_compIn_of_ne hne
  have hpdF : (𝒞 : Set (Finset V)).PairwiseDisjoint (· ∩ F) := fun A hA B hB hne =>
    (hpd hA hB hne).mono inter_subset_left inter_subset_left
  have hT_eq : T = 𝒞.biUnion id := by
    ext u
    simp only [mem_biUnion, id, 𝒞, mem_image]
    constructor
    · intro hu
      exact ⟨_, ⟨u, hu, rfl⟩, self_mem_compIn (hTS hu)⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, hu⟩
      exact hT v hv hu
  have hTF_eq : T ∩ F = 𝒞.biUnion (· ∩ F) := by
    rw [hT_eq, biUnion_inter]
    rfl
  rw [hTF_eq, card_biUnion hpdF, mul_sum]
  conv_lhs => rw [hT_eq, card_biUnion hpd]
  refine sum_le_sum fun A hA => ?_
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hA
  exact hC u hu

/-! ### Connectedness of unions -/

/-- **Star unions.** If `Z ⊆ X` is connected and every vertex of `X` lies in a connected subset
of `X` meeting `Z`, then `X` is connected. -/
theorem IsConnectedFinset.of_star [DecidableEq V] {G : SimpleGraph V} {Z X : Finset V}
    (hZ : G.IsConnectedFinset Z) (hZX : Z ⊆ X)
    (hstar : ∀ x ∈ X, ∃ Y ⊆ X, G.IsConnectedFinset Y ∧ x ∈ Y ∧ (Y ∩ Z).Nonempty) :
    G.IsConnectedFinset X := by
  classical
  obtain ⟨z₀, hz₀⟩ := hZ.nonempty
  have reach : ∀ x (hx : x ∈ X),
      (G.induce (X : Set V)).Reachable ⟨z₀, hZX hz₀⟩ ⟨x, hx⟩ := by
    intro x hx
    obtain ⟨Y, hYX, hY, hxY, z, hz⟩ := hstar x hx
    obtain ⟨hzY, hzZ⟩ := mem_inter.1 hz
    have h1 := (hZ.preconnected ⟨z₀, hz₀⟩ ⟨z, hzZ⟩).induce_mono (B := (X : Set V))
      (fun y hy => hZX hy)
    have h2 := (hY.preconnected ⟨z, hzY⟩ ⟨x, hxY⟩).induce_mono (B := (X : Set V))
      (fun y hy => hYX hy)
    exact h1.trans h2
  have : Nonempty (X : Set V) := ⟨⟨z₀, hZX hz₀⟩⟩
  exact Connected.mk fun a b => (reach a.val a.property).symm.trans (reach b.val b.property)

/-! ### Time span of connected sets -/

private theorem abs_sub_le_length {G : SimpleGraph V} (f : V → ℤ)
    (hf : ∀ a b, G.Adj a b → |f a - f b| ≤ 1) {A : Set V} {x y : A}
    (W : (G.induce A).Walk x y) : |f x - f y| ≤ W.length := by
  induction W with
  | nil => simp
  | @cons a b c hab W ih =>
    have h1 := hf a b hab
    rw [Walk.length_cons]
    push_cast
    calc |f a - f c| = |(f a - f b) + (f b - f c)| := by ring_nf
      _ ≤ |f a - f b| + |f b - f c| := abs_add_le _ _
      _ ≤ 1 + W.length := add_le_add h1 ih
      _ = W.length + 1 := add_comm _ _

/-- **Time span of a connected set** (the temporal-extent count of DKLP §6.1–6.2). If `f`
changes by at most one along every edge of `G`, then over a connected set `C` its values differ
by less than `|C|`. -/
theorem abs_sub_lt_card_of_isConnectedFinset {G : SimpleGraph V} (f : V → ℤ)
    (hf : ∀ a b, G.Adj a b → |f a - f b| ≤ 1) {C : Finset V} (hC : G.IsConnectedFinset C)
    {a b : V} (ha : a ∈ C) (hb : b ∈ C) : |f a - f b| < C.card := by
  classical
  obtain ⟨W⟩ := hC.preconnected ⟨a, ha⟩ ⟨b, hb⟩
  have hlen := (W.bypass_isPath).length_lt
  have hcard : Fintype.card (C : Set V) = C.card := by simp
  rw [hcard] at hlen
  have := abs_sub_le_length (A := (C : Set V)) f hf W.bypass
  exact this.trans_lt (by exact_mod_cast hlen)

end SimpleGraph

namespace LabelledCycles

open SimpleGraph

variable {ι V : Type*} [DecidableEq V]

/-! ### The label graph -/

/-- The label graph of a decoding graph (DKLP §6.2: the connectivity of chains): two distinct
labels are adjacent when they share an end. -/
def labelGraph (ends : ι → V × V) : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j => Incident ends j (ends i).1 ∨ Incident ends j (ends i).2

omit [DecidableEq V] in
theorem labelGraph_adj_iff {ends : ι → V × V} {i j : ι} :
    (labelGraph ends).Adj i j ↔ i ≠ j ∧ ∃ v, Incident ends i v ∧ Incident ends j v := by
  rw [labelGraph, fromRel_adj]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ((h | h) | (h | h))
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩
  · rintro ⟨v, hi | hi, hj⟩ <;> subst hi
    · exact Or.inl (Or.inl hj)
    · exact Or.inl (Or.inr hj)

variable [DecidableEq ι]

instance (ends : ι → V × V) : DecidableRel (labelGraph ends).Adj := fun i j =>
  decidable_of_iff (i ≠ j ∧ ((Incident ends j (ends i).1 ∨ Incident ends j (ends i).2) ∨
    (Incident ends i (ends j).1 ∨ Incident ends i (ends j).2))) (by rw [labelGraph, fromRel_adj])

/-- **Degree of the label graph.** If every vertex meets at most `D + 1` labels, every label
has at most `2 D` neighbours. -/
theorem labelGraph_degree_le [Fintype ι] (ends : ι → V × V) {D : ℕ}
    (deg : ∀ x, degreeIn ends univ x ≤ D + 1) (i : ι) :
    ((labelGraph ends).neighborFinset i).card ≤ 2 * D := by
  set A₁ := (univ.filter fun j => Incident ends j (ends i).1).erase i
  set A₂ := (univ.filter fun j => Incident ends j (ends i).2).erase i
  have hsub : (labelGraph ends).neighborFinset i ⊆ A₁ ∪ A₂ := by
    intro j hj
    rw [mem_neighborFinset] at hj
    obtain ⟨hne, v, hiv, hjv⟩ := labelGraph_adj_iff.1 hj
    rcases hiv with h | h <;> subst h
    · exact mem_union_left _ (mem_erase.2 ⟨hne.symm, mem_filter.2 ⟨mem_univ _, hjv⟩⟩)
    · exact mem_union_right _ (mem_erase.2 ⟨hne.symm, mem_filter.2 ⟨mem_univ _, hjv⟩⟩)
  have h₁ : A₁.card ≤ D := by
    have := deg (ends i).1
    rw [card_erase_of_mem (s := univ.filter fun j => Incident ends j (ends i).1)
      (mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩)]
    unfold degreeIn at this
    omega
  have h₂ : A₂.card ≤ D := by
    have := deg (ends i).2
    rw [card_erase_of_mem (s := univ.filter fun j => Incident ends j (ends i).2)
      (mem_filter.2 ⟨mem_univ _, Or.inr rfl⟩)]
    unfold degreeIn at this
    omega
  calc _ ≤ (A₁ ∪ A₂).card := card_le_card hsub
    _ ≤ A₁.card + A₂.card := card_union_le _ _
    _ ≤ 2 * D := by omega

/-! ### Parities of unions of components -/

omit [DecidableEq ι] in
/-- **Parities of a union of components.** If `T ⊆ S` contains, with each label, every label of
`S` adjacent to it in the label graph, then at a vertex met by `T` the parities of `T` and `S`
agree. -/
theorem marks_of_saturated [Finite ι] (ends : ι → V × V) {S T : Finset ι} (hTS : T ⊆ S)
    (hsat : ∀ i ∈ T, ∀ j ∈ S, (labelGraph ends).Adj i j → j ∈ T) {v : V} {i : ι}
    (hi : i ∈ T) (hiv : Incident ends i v) : marks ends T v = marks ends S v := by
  classical
  have split : S = T ∆ (S \ T) := by
    rw [(disjoint_sdiff : Disjoint T (S \ T)).symmDiff_eq_sup, union_sdiff_of_subset hTS]
  conv_rhs => rw [split]
  refine (marks_symmDiff_apply_of_not_incident ends _ _ ?_).symm
  intro j hj hjv
  obtain ⟨hjS, hjT⟩ := mem_sdiff.1 hj
  have hij : i ≠ j := fun h => hjT (h ▸ hi)
  exact hjT (hsat i hi j hjS (labelGraph_adj_iff.2 ⟨hij, v, hiv, hjv⟩))

omit [DecidableEq ι] in
/-- A set of labels none of which meets `v` has parity zero at `v`. -/
theorem marks_eq_zero_of_not_incident (ends : ι → V × V) {T : Finset ι} {v : V}
    (h : ∀ i ∈ T, ¬Incident ends i v) : marks ends T v = 0 := by
  simp only [marks, Finset.sum_apply]
  exact sum_eq_zero fun i hi => edgeMark_eq_zero_of_not_incident ends (h i hi)

end LabelledCycles
