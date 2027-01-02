/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.Classical.Decoding
import FTQCLean.ForMathlib.Combinatorics.Walks.ConnectedSetCount

/-!
# Binary distance problems and cluster-halving decoders

The decoding interface of `FTQCLean.FT.Counting.Peierls`: binary distance problems, their
coordinate adjacency graphs, syndrome decoders and heralded-erasure decoders, and the
combinatorial facts about them that the Peierls bounds use. The probability bounds themselves are
in `FTQCLean.FT.Counting.Peierls`. The definitions are kept apart from the bounds so that the many
modules that use only the interface (the detector error models of `FTQCLean.Circuit.Dem`, for
instance) do not depend on the probability theory; see `docs/build_cost_imports.md`.

Given a binary distance problem `P = (H, L)` on coordinates `ι`, two distinct coordinates are
adjacent in `P.adjGraph` if some row of `H` acts nontrivially on both. Any vector `e` with
`H *ᵥ e = 0` splits across the connected components of `P.adjGraph` induced on `supp e`, so every
logical operator has a connected logical component, and every minimum-weight decoder is
cluster-halving.

Sources:
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead* (`1310.2984v3`),
  Section 3;
* H. Zhou et al., *Algorithmic Fault Tolerance for Fast Quantum Computing* (`2406.17653v2`),
  SI Theorem 10.

## Main definitions

* `DistProblem Con Obs ι`: binary linear distance problem with check matrix `H` and observable
  matrix `L`.
* `DistProblem.IsLogical`, `DistProblem.DistGE`, `DistProblem.adjGraph`: nontrivial logical
  operators, distance predicate, and coordinate adjacency graph.
* `Decoder P`, `Decoder.IsConsistent`, `Decoder.IsMinWeight`, `Decoder.IsClusterHalving`:
  syndrome decoders and the cluster-halving property.
* `ErasureDecoder P` and its `IsConsistent`, `IsMinWeight`, `IsClusterHalving`: heralded-erasure
  syndrome decoders.
* `SimpleGraph.componentOf`: the connected component of a vertex in an induced subgraph.

## Main statements

* `DistProblem.degree_adjGraph_le`: `(r, c)`-LDPC degree bound `Δ ≤ (r - 1) * c`.
* `DistProblem.mulVec_eq_zero_of_component`: connected-component kernel splitting lemma.
* `DistProblem.exists_connected_logical_component`: every logical operator has a connected logical
  component.
* `Decoder.IsMinWeight.isClusterHalving`: every minimum-weight decoder is cluster-halving.
* `Decoder.IsClusterHalving.exists_halfFaulty_cluster_of_fail`: logical failure yields a
  half-faulty connected cluster of size at least `d`.
* `ErasureDecoder.IsMinWeight.isClusterHalving`,
  `ErasureDecoder.IsClusterHalving.exists_erasureHalfFaulty_cluster_of_fail`: heralded-erasure
  counterparts.
-/

open Finset Matrix

/-! ### Supports, indicators, and restrictions of binary vectors -/

namespace F2

variable {ι : Type*}

theorem mem_support_iff_eq_one [Fintype ι] {f : ι → F2} {i : ι} : i ∈ support f ↔ f i = 1 := by
  rw [mem_support]
  exact ⟨F2.eq_one_of_ne_zero, fun h => h ▸ one_ne_zero⟩

theorem restrict_eq_indicator_of_subset [Fintype ι] [DecidableEq ι] {C : Finset ι} {f : ι → F2}
    (hC : C ⊆ support f) : restrict C f = indicator C := by
  funext i
  by_cases hi : i ∈ C
  · simp [hi, F2.eq_one_of_ne_zero (mem_support.1 (hC hi))]
  · simp [hi]

theorem support_restrict [Fintype ι] [DecidableEq ι] (C : Finset ι) (f : ι → F2) :
    support (restrict C f) = C ∩ support f := by
  ext i
  by_cases hi : i ∈ C <;> simp [hi]

theorem hammingNorm_restrict_of_subset [Fintype ι] [DecidableEq ι] {C : Finset ι} {f : ι → F2}
    (hC : C ⊆ support f) : hammingNorm (restrict C f) = C.card := by
  rw [restrict_eq_indicator_of_subset hC, hammingNorm_indicator]

end F2

/-! ### Connected components of induced subgraphs -/

namespace SimpleGraph

/-- The connected component of `u` inside the induced subgraph `G.induce S`. -/
noncomputable def componentOf {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (u : V) : Finset V :=
  open Classical in
  S.filter fun v =>
    ∃ hu : u ∈ S, ∃ hv : v ∈ S, (G.induce (S : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩

theorem mem_componentOf {V : Type*} {G : SimpleGraph V} {S : Finset V} {u v : V} :
    v ∈ componentOf G S u ↔
      ∃ hu : u ∈ S, ∃ hv : v ∈ S, (G.induce (S : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  simp only [componentOf, mem_filter]
  exact ⟨fun h => h.2, fun ⟨hu, hv, hr⟩ => ⟨hv, hu, hv, hr⟩⟩

theorem self_mem_componentOf {V : Type*} {G : SimpleGraph V} {S : Finset V} {u : V}
    (hu : u ∈ S) : u ∈ componentOf G S u :=
  mem_componentOf.2 ⟨hu, hu, SimpleGraph.Reachable.refl _⟩

theorem componentOf_subset {V : Type*} (G : SimpleGraph V) (S : Finset V) (u : V) :
    componentOf G S u ⊆ S := by
  classical
  exact filter_subset _ _

theorem componentOf_eq_of_mem {V : Type*} {G : SimpleGraph V} {S : Finset V} {u v : V}
    (hv : v ∈ componentOf G S u) : componentOf G S v = componentOf G S u := by
  obtain ⟨huS, hvS, huv⟩ := mem_componentOf.1 hv
  ext w
  simp only [mem_componentOf]
  constructor
  · rintro ⟨_, hwS, hvw⟩
    exact ⟨huS, hwS, huv.trans hvw⟩
  · rintro ⟨_, hwS, huw⟩
    exact ⟨hvS, hwS, huv.symm.trans huw⟩

theorem disjoint_componentOf_of_ne {V : Type*} {G : SimpleGraph V}
    {S : Finset V} {u₁ u₂ : V} (hne : componentOf G S u₁ ≠ componentOf G S u₂) :
    Disjoint (componentOf G S u₁) (componentOf G S u₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  exact hne ((componentOf_eq_of_mem hw₁).symm.trans (componentOf_eq_of_mem hw₂))

theorem componentOf_isolated {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {u : V} :
    ∀ x ∈ componentOf G S u, ∀ y ∈ S \ componentOf G S u, ¬ G.Adj x y := by
  intro x hx y hy hadj
  obtain ⟨huS, hxS, hux⟩ := mem_componentOf.1 hx
  obtain ⟨hyS, hyNot⟩ := mem_sdiff.1 hy
  have hadj' : (G.induce (S : Set V)).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hadj
  exact hyNot (mem_componentOf.2 ⟨huS, hyS, hux.trans hadj'.reachable⟩)

theorem reachable_induce_componentOf {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {u : V} (hu : u ∈ S) {a b : (S : Set V)}
    (ha : (G.induce (S : Set V)).Reachable ⟨u, hu⟩ a)
    (W : (G.induce (S : Set V)).Walk a b) :
    (G.induce (componentOf G S u : Set V)).Reachable
      ⟨a.val, mem_componentOf.2 ⟨hu, a.property, ha⟩⟩
      ⟨b.val, mem_componentOf.2 ⟨hu, b.property, ha.trans ⟨W⟩⟩⟩ := by
  induction W with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy W' ih =>
    have hy : (G.induce (S : Set V)).Reachable ⟨u, hu⟩ y := ha.trans hxy.reachable
    have hstep : (G.induce (componentOf G S u : Set V)).Adj
        ⟨x.val, mem_componentOf.2 ⟨hu, x.property, ha⟩⟩
        ⟨y.val, mem_componentOf.2 ⟨hu, y.property, hy⟩⟩ := hxy
    exact hstep.reachable.trans (ih hy)

theorem isConnectedFinset_componentOf {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {u : V} (hu : u ∈ S) : G.IsConnectedFinset (componentOf G S u) := by
  have : Nonempty (componentOf G S u : Set V) := ⟨⟨u, self_mem_componentOf hu⟩⟩
  refine SimpleGraph.Connected.mk fun a b => ?_
  obtain ⟨_, haS, ⟨Wa⟩⟩ := mem_componentOf.1 a.property
  obtain ⟨_, hbS, ⟨Wb⟩⟩ := mem_componentOf.1 b.property
  have hra :=
    reachable_induce_componentOf hu (SimpleGraph.Reachable.refl (⟨u, hu⟩ : (S : Set V))) Wa
  have hrb :=
    reachable_induce_componentOf hu (SimpleGraph.Reachable.refl (⟨u, hu⟩ : (S : Set V))) Wb
  exact hra.symm.trans hrb

end SimpleGraph

namespace PeierlsPrivate

open SimpleGraph

private lemma sum_restrict_components {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) (e : ι → F2) :
    ∑ C ∈ (F2.support e).image (componentOf G (F2.support e)), F2.restrict C e = e := by
  funext i
  rw [Finset.sum_apply]
  by_cases hi : i ∈ F2.support e
  · rw [Finset.sum_eq_single (componentOf G (F2.support e) i)]
    · simp [self_mem_componentOf hi]
    · intro C hC hne
      obtain ⟨u, _, rfl⟩ := mem_image.1 hC
      have hnot : i ∉ componentOf G (F2.support e) u :=
        disjoint_right.1 (disjoint_componentOf_of_ne hne) (self_mem_componentOf hi)
      simp [hnot]
    · intro hnot
      exact (hnot (mem_image_of_mem _ hi)).elim
  · have hei : e i = 0 := not_not.1 (F2.mem_support.not.1 hi)
    rw [hei]
    exact Finset.sum_eq_zero fun C _ => by simp [hei]

end PeierlsPrivate

/-- If a sum over a finite set of graph vertices is nonzero, some connected
component contributes a nonzero sum. The component is isolated in the
induced graph, including when it consists of a vertex of degree zero. -/
theorem SimpleGraph.exists_isolated_connected_sum_ne_zero {V M : Type*} [DecidableEq V]
    [AddCommMonoid M] (G : SimpleGraph V) (S : Finset V) (f : V → M)
    (hne : ∑ v ∈ S, f v ≠ 0) :
    ∃ C : Finset V, C ⊆ S ∧ G.IsConnectedFinset C ∧
      (∀ i ∈ C, ∀ j ∈ S \ C, ¬ G.Adj i j) ∧ ∑ v ∈ C, f v ≠ 0 := by
  classical
  let comp := SimpleGraph.componentOf G S
  let parts := S.image comp
  have fiber {C : Finset V} (hC : C ∈ parts) : S.filter (fun j => comp j = C) = C := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hC
    ext v
    constructor
    · intro hv
      obtain ⟨hS,he⟩ := mem_filter.mp hv
      exact he ▸ SimpleGraph.self_mem_componentOf (G := G) hS
    · intro hv
      exact mem_filter.mpr ⟨SimpleGraph.componentOf_subset G S u hv,
        SimpleGraph.componentOf_eq_of_mem hv⟩
  have hsum : ∑ C ∈ parts, ∑ v ∈ C, f v = ∑ v ∈ S, f v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := comp) (t := parts)
      (fun i (hi : i ∈ S) => Finset.mem_image_of_mem _ hi) f]
    exact Finset.sum_congr rfl fun C hC => by rw [fiber hC]
  obtain ⟨C,hC,hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ hne)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hC
  exact ⟨comp u, SimpleGraph.componentOf_subset G S u,
    SimpleGraph.isConnectedFinset_componentOf hu, SimpleGraph.componentOf_isolated, hf⟩


/-! ### Binary distance problems and adjacency graphs -/

/-- A binary linear distance problem: parity checks `H` and logical observables `L` on
coordinates `ι`. -/
structure DistProblem (Con Obs ι : Type*) [Fintype Con] [Fintype Obs] [Fintype ι] where
  /-- Parity-check (constraint) matrix. -/
  H : Matrix Con ι F2
  /-- Logical-observable matrix. -/
  L : Matrix Obs ι F2

namespace DistProblem

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]

/-- A binary vector `f` is a nontrivial logical operator of `P` if it satisfies every check
(`H *ᵥ f = 0`) and flips at least one observable (`L *ᵥ f ≠ 0`). -/
def IsLogical (P : DistProblem Con Obs ι) (f : ι → F2) : Prop :=
  P.H *ᵥ f = 0 ∧ P.L *ᵥ f ≠ 0

/-- The distance of `P` is at least `d`: every nontrivial logical operator has Hamming weight at
least `d`. -/
def DistGE (P : DistProblem Con Obs ι) (d : ℕ) : Prop :=
  ∀ f, P.IsLogical f → d ≤ hammingNorm f

/-- The coordinate adjacency graph of `P`: two distinct coordinates are adjacent if and only if
some check of `P.H` acts nontrivially on both (Gottesman `1310.2984v3`, Section 3). -/
def adjGraph (P : DistProblem Con Obs ι) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ∃ c : Con, P.H c i ≠ 0 ∧ P.H c j ≠ 0
  symm := ⟨fun _ _ ⟨hne, c, hi, hj⟩ => ⟨hne.symm, c, hj, hi⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelAdjGraph [DecidableEq ι] (P : DistProblem Con Obs ι) :
    DecidableRel P.adjGraph.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ ∃ _ : Con, _))

/-- **LDPC degree bound** (Gottesman `1310.2984v3`, Section 3, p. 5): if every row of `P.H` has
Hamming weight at most `r` and every column has Hamming weight at most `c`, then every vertex of
`P.adjGraph` has degree at most `(r - 1) * c`. -/
theorem degree_adjGraph_le (P : DistProblem Con Obs ι) [DecidableRel P.adjGraph.Adj] {r c : ℕ}
    (hrow : ∀ k, hammingNorm (P.H.row k) ≤ r) (hcol : ∀ i, hammingNorm (P.H.col i) ≤ c)
    (v : ι) :
    (P.adjGraph.neighborFinset v).card ≤ (r - 1) * c := by
  classical
  set checks : Finset Con := Finset.univ.filter fun k => P.H k v ≠ 0
  have hchecks_card : checks.card ≤ c := hcol v
  have hsub : P.adjGraph.neighborFinset v ⊆
      checks.biUnion fun k => (Finset.univ.filter fun u : ι => P.H k u ≠ 0).erase v := by
    intro u hu
    obtain ⟨hvu, k, hkv, hku⟩ := (SimpleGraph.mem_neighborFinset P.adjGraph v u).1 hu
    refine mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ k, hkv⟩, ?_⟩
    exact mem_erase.2 ⟨hvu.symm, mem_filter.2 ⟨mem_univ u, hku⟩⟩
  calc (P.adjGraph.neighborFinset v).card
      ≤ (checks.biUnion fun k => (Finset.univ.filter fun u : ι => P.H k u ≠ 0).erase v).card :=
        card_le_card hsub
    _ ≤ ∑ k ∈ checks, ((Finset.univ.filter fun u : ι => P.H k u ≠ 0).erase v).card :=
        card_biUnion_le
    _ ≤ ∑ _k ∈ checks, (r - 1) := by
        refine sum_le_sum fun k hk => ?_
        have hkv : v ∈ Finset.univ.filter fun u : ι => P.H k u ≠ 0 :=
          mem_filter.2 ⟨mem_univ v, (mem_filter.1 hk).2⟩
        rw [card_erase_of_mem hkv]
        exact Nat.sub_le_sub_right (hrow k) 1
    _ = checks.card * (r - 1) := by rw [sum_const, smul_eq_mul]
    _ = (r - 1) * checks.card := mul_comm _ _
    _ ≤ (r - 1) * c := Nat.mul_le_mul_left (r - 1) hchecks_card

/-- **Connected-component kernel splitting**: if `P.H *ᵥ e = 0` and `C` has no edge in
`P.adjGraph` to `supp e \ C`, then the restriction `e|_C` also satisfies `P.H *ᵥ (e|_C) = 0`. -/
theorem mulVec_eq_zero_of_component [DecidableEq ι] (P : DistProblem Con Obs ι) {e : ι → F2}
    (he : P.H *ᵥ e = 0) {C : Finset ι}
    (hiso : ∀ u ∈ C, ∀ v ∈ F2.support e \ C, ¬ P.adjGraph.Adj u v) :
    P.H *ᵥ F2.restrict C e = 0 := by
  funext k
  change (P.H *ᵥ F2.restrict C e) k = 0
  by_cases hhit : ∃ u ∈ C, P.H k u ≠ 0
  · obtain ⟨u, huC, hku⟩ := hhit
    have hEq : (P.H *ᵥ F2.restrict C e) k = (P.H *ᵥ e) k := by
      simp only [Matrix.mulVec, dotProduct]
      refine sum_congr rfl fun i _ => ?_
      by_cases hiC : i ∈ C
      · simp [hiC]
      · simp only [F2.restrict_apply, hiC, ↓reduceIte, mul_zero]
        by_cases hie : i ∈ F2.support e
        · have hki : P.H k i = 0 := by
            by_contra hki
            have hui : u ≠ i := fun h => hiC (h ▸ huC)
            exact hiso u huC i (mem_sdiff.2 ⟨hie, hiC⟩) ⟨hui, k, hku, hki⟩
          rw [hki, zero_mul]
        · have hei : e i = 0 := not_not.1 (F2.mem_support.not.1 hie)
          rw [hei, mul_zero]
    rw [hEq, he, Pi.zero_apply]
  · push Not at hhit
    simp only [Matrix.mulVec, dotProduct]
    refine sum_eq_zero fun i _ => ?_
    by_cases hiC : i ∈ C
    · rw [hhit i hiC, zero_mul]
    · simp [hiC]

/-- **Logical component existence**: every nontrivial logical operator `e` of `P` has a connected
component `C` of `supp e` in `P.adjGraph` whose restriction `e|_C` is itself a nontrivial logical
operator. -/
theorem exists_connected_logical_component [DecidableEq ι] (P : DistProblem Con Obs ι)
    {e : ι → F2} (he : P.IsLogical e) :
    ∃ C : Finset ι,
      C ⊆ F2.support e ∧
      P.adjGraph.IsConnectedFinset C ∧
      (∀ u ∈ C, ∀ v ∈ F2.support e \ C, ¬ P.adjGraph.Adj u v) ∧
      P.IsLogical (F2.restrict C e) := by
  set 𝒞 := (F2.support e).image (SimpleGraph.componentOf P.adjGraph (F2.support e))
  have hsum : ∑ C ∈ 𝒞, P.L *ᵥ F2.restrict C e = P.L *ᵥ e := by
    conv_rhs => rw [← PeierlsPrivate.sum_restrict_components P.adjGraph e]
    exact (map_sum P.L.mulVecLin (fun C => F2.restrict C e) 𝒞).symm
  have hex : ∃ C ∈ 𝒞, P.L *ᵥ F2.restrict C e ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply he.2
    rw [← hsum]
    exact sum_eq_zero fun C hC => hzero C hC
  obtain ⟨C, hCmem, hCL⟩ := hex
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hCmem
  have hsub : SimpleGraph.componentOf P.adjGraph (F2.support e) u ⊆ F2.support e :=
    SimpleGraph.componentOf_subset P.adjGraph (F2.support e) u
  have hconn : P.adjGraph.IsConnectedFinset
      (SimpleGraph.componentOf P.adjGraph (F2.support e) u) :=
    SimpleGraph.isConnectedFinset_componentOf hu
  have hiso : ∀ x ∈ SimpleGraph.componentOf P.adjGraph (F2.support e) u,
      ∀ y ∈ F2.support e \ SimpleGraph.componentOf P.adjGraph (F2.support e) u,
      ¬ P.adjGraph.Adj x y :=
    SimpleGraph.componentOf_isolated
  refine ⟨SimpleGraph.componentOf P.adjGraph (F2.support e) u, hsub, hconn, hiso, ?_, hCL⟩
  exact P.mulVec_eq_zero_of_component he.1 hiso

/-- Swapping a correction on a cluster `C` of the residual changes its weight by exactly
`2 |C ∩ supp f| - |C|`. -/
theorem hammingNorm_swap [DecidableEq ι] {f x : ι → F2} {C : Finset ι}
    (hC : C ⊆ F2.support (f + x)) :
    hammingNorm (x + F2.restrict C (f + x)) + #C =
      hammingNorm x + 2 * #(C ∩ F2.support f) := by
  set x' := x + F2.restrict C (f + x)
  have hsplit : ∀ y : ι → F2,
      hammingNorm y =
        (∑ i ∈ C, if y i ≠ 0 then 1 else 0) + (∑ i ∈ Cᶜ, if y i ≠ 0 then 1 else 0) := by
    intro y
    rw [hammingNorm, card_filter, sum_add_sum_compl C]
  have hcompl : (∑ i ∈ Cᶜ, if x' i ≠ 0 then 1 else 0) = ∑ i ∈ Cᶜ, if x i ≠ 0 then 1 else 0 := by
    refine sum_congr rfl fun i hi => ?_
    have hiC : i ∉ C := mem_compl.1 hi
    simp [x', hiC]
  have hon : ∀ i ∈ C, x' i = f i := fun i hi => by
    simp only [x', Pi.add_apply, F2.restrict_apply, hi, ↓reduceIte]
    rw [add_left_comm, F2.add_self, add_zero]
  have hcardf : #(C ∩ F2.support f) = ∑ i ∈ C, if f i ≠ 0 then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext i
    simp
  have hx'C : (∑ i ∈ C, if x' i ≠ 0 then 1 else 0) = #(C ∩ F2.support f) := by
    rw [hcardf]
    exact sum_congr rfl fun i hi => by rw [hon i hi]
  have hxC : (∑ i ∈ C, if x i ≠ 0 then 1 else 0) + #(C ∩ F2.support f) = #C := by
    rw [hcardf, ← sum_add_distrib]
    calc ∑ i ∈ C, ((if x i ≠ 0 then 1 else 0) + if f i ≠ 0 then 1 else 0)
        = ∑ _i ∈ C, 1 := by
          refine sum_congr rfl fun i hi => ?_
          have hei : (f + x) i ≠ 0 := F2.mem_support.1 (hC hi)
          simp only [Pi.add_apply] at hei
          revert hei
          generalize f i = a
          generalize x i = b
          revert a b
          decide
      _ = #C := by simp
  rw [hsplit x', hsplit x, hcompl, hx'C]
  omega

end DistProblem

/-! ### Syndrome decoders and the cluster-halving property -/

/-- A syndrome decoder for a binary distance problem `P`: maps a syndrome `Con → F2` to a
correction vector `ι → F2`. -/
structure Decoder {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
    (P : DistProblem Con Obs ι) where
  /-- Decoding map sending a syndrome to an estimated error / correction vector. -/
  decode : (Con → F2) → (ι → F2)

/-- The canonical minimum-weight syndrome decoder for a binary distance problem `P`. -/
noncomputable def DistProblem.minWeightDecoder {Con Obs ι : Type*} [Fintype Con] [Fintype Obs]
    [Fintype ι] (P : DistProblem Con Obs ι) : Decoder P where
  decode := LinearCode.minWeightDecoder P.H

namespace Decoder

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
variable {P : DistProblem Con Obs ι}

/-- A decoder is consistent if on every valid syndrome `H *ᵥ f` it outputs a vector with the same
syndrome. -/
def IsConsistent (dec : Decoder P) : Prop :=
  ∀ f : ι → F2, P.H *ᵥ (dec.decode (P.H *ᵥ f)) = P.H *ᵥ f

/-- A decoder is minimum-weight if it is consistent and returns a vector of least Hamming weight
among all vectors with the same syndrome. -/
def IsMinWeight (dec : Decoder P) : Prop :=
  dec.IsConsistent ∧
    ∀ f e : ι → F2, P.H *ᵥ e = P.H *ᵥ f → hammingNorm (dec.decode (P.H *ᵥ f)) ≤ hammingNorm e

/-- A decoder is cluster-halving if it is consistent and on every isolated cluster `C` of the
residual error `f + dec (H *ᵥ f)`, at least half of the coordinates of `C` lie in `supp f`
(`|C| ≤ 2 * |C ∩ supp f|`). -/
def IsClusterHalving [DecidableEq ι] (dec : Decoder P) : Prop :=
  dec.IsConsistent ∧
    ∀ f : ι → F2, ∀ C : Finset ι,
      C ⊆ F2.support (f + dec.decode (P.H *ᵥ f)) →
      (∀ u ∈ C, ∀ v ∈ F2.support (f + dec.decode (P.H *ᵥ f)) \ C, ¬ P.adjGraph.Adj u v) →
      C.card ≤ 2 * (C ∩ F2.support f).card

/-- The canonical minimum-weight decoder satisfies `Decoder.IsMinWeight`. -/
theorem _root_.DistProblem.isMinWeight_minWeightDecoder (P : DistProblem Con Obs ι) :
    P.minWeightDecoder.IsMinWeight :=
  ⟨fun f => LinearCode.mulVec_minWeightDecoder ⟨f, rfl⟩,
   fun _ _ he => LinearCode.hammingNorm_minWeightDecoder_le he⟩

/-- **Every minimum-weight decoder is cluster-halving** (Gottesman `1310.2984v3`, Theorem 3;
Zhou et al. `2406.17653v2`, SI Theorem 10). -/
theorem IsMinWeight.isClusterHalving [DecidableEq ι] {dec : Decoder P} (hmin : dec.IsMinWeight) :
    dec.IsClusterHalving := by
  refine ⟨hmin.1, fun f C hC hiso => ?_⟩
  set c : ι → F2 := dec.decode (P.H *ᵥ f)
  have hrestr : P.H *ᵥ F2.restrict C (f + c) = 0 :=
    P.mulVec_eq_zero_of_component (by rw [Matrix.mulVec_add, hmin.1 f, F2.vec_add_self]) hiso
  have hle : hammingNorm c ≤ hammingNorm (c + F2.restrict C (f + c)) :=
    hmin.2 f _ (by rw [Matrix.mulVec_add, hmin.1 f, hrestr, add_zero])
  have hw := DistProblem.hammingNorm_swap hC
  omega

/-- If a cluster-halving decoder fails logically on an error `f` for a problem of distance at least
`d`, then `P.adjGraph` contains a connected cluster `C` of size at least `d` with at least half of
its coordinates in `supp f`. -/
theorem IsClusterHalving.exists_halfFaulty_cluster_of_fail [DecidableEq ι] {dec : Decoder P}
    (hdec : dec.IsClusterHalving) {d : ℕ} (hd : P.DistGE d) {f : ι → F2}
    (hfail : P.L *ᵥ (f + dec.decode (P.H *ᵥ f)) ≠ 0) :
    ∃ C : Finset ι,
      d ≤ C.card ∧ P.adjGraph.IsConnectedFinset C ∧ C.card ≤ 2 * (C ∩ F2.support f).card := by
  set e : ι → F2 := f + dec.decode (P.H *ᵥ f)
  have heLog : P.IsLogical e :=
    ⟨by rw [show e = f + dec.decode (P.H *ᵥ f) from rfl, Matrix.mulVec_add, hdec.1 f,
      F2.vec_add_self], hfail⟩
  obtain ⟨C, hC, hconn, hiso, hClog⟩ := P.exists_connected_logical_component heLog
  have hdC : d ≤ C.card := by
    have h := hd (F2.restrict C e) hClog
    rwa [F2.hammingNorm_restrict_of_subset hC] at h
  exact ⟨C, hdC, hconn, hdec.2 f C hC hiso⟩

end Decoder

/-! ### Heralded-erasure syndrome decoders -/

/-- A heralded-erasure syndrome decoder for a binary distance problem `P`: given the heralded
erasure set `E : Finset ι` and the syndrome `s : Con → F2`, it outputs a correction vector
`ι → F2`. -/
structure ErasureDecoder {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
    (P : DistProblem Con Obs ι) where
  /-- Decoding map from erasure set and syndrome to an estimated error / correction vector. -/
  decode : Finset ι → (Con → F2) → (ι → F2)

/-- The canonical erasure-aware minimum-weight decoder for `P`, minimizing Hamming weight outside
the heralded erasure set `E`. -/
noncomputable def DistProblem.minWeightErasureDecoder {Con Obs ι : Type*} [Fintype Con]
    [Fintype Obs] [Fintype ι] [DecidableEq ι] (P : DistProblem Con Obs ι) :
    ErasureDecoder P where
  decode E s :=
    open Classical in
    if hs : ∃ e : ι → F2, P.H *ᵥ e = s then
      Function.argminOn (fun e => (F2.support e \ E).card) {e | P.H *ᵥ e = s} hs
    else
      0

namespace ErasureDecoder

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
variable {P : DistProblem Con Obs ι}

/-- An erasure decoder is consistent if on every erasure set `E` and valid syndrome `H *ᵥ f`, it
outputs a vector with the same syndrome. -/
def IsConsistent (dec : ErasureDecoder P) : Prop :=
  ∀ E : Finset ι, ∀ f : ι → F2, P.H *ᵥ (dec.decode E (P.H *ᵥ f)) = P.H *ᵥ f

/-- An erasure decoder is minimum-weight if it is consistent and minimizes the number of unerased
coordinates in its support among all vectors matching the syndrome. -/
def IsMinWeight [DecidableEq ι] (dec : ErasureDecoder P) : Prop :=
  dec.IsConsistent ∧
    ∀ E : Finset ι, ∀ f e : ι → F2, P.H *ᵥ e = P.H *ᵥ f →
      (F2.support (dec.decode E (P.H *ᵥ f)) \ E).card ≤ (F2.support e \ E).card

/-- An erasure decoder is cluster-halving if it is consistent and on every isolated cluster `C` of
the residual error `f + dec E (H *ᵥ f)`, we have
`|C| ≤ |C ∩ E| + 2 * |(C \ E) ∩ supp f|`. -/
def IsClusterHalving [DecidableEq ι] (dec : ErasureDecoder P) : Prop :=
  dec.IsConsistent ∧
    ∀ E : Finset ι, ∀ f : ι → F2, ∀ C : Finset ι,
      C ⊆ F2.support (f + dec.decode E (P.H *ᵥ f)) →
      (∀ u ∈ C, ∀ v ∈ F2.support (f + dec.decode E (P.H *ᵥ f)) \ C, ¬ P.adjGraph.Adj u v) →
      C.card ≤ (C ∩ E).card + 2 * ((C \ E) ∩ F2.support f).card

/-- The canonical erasure-aware minimum-weight decoder satisfies `ErasureDecoder.IsMinWeight`. -/
theorem _root_.DistProblem.isMinWeight_minWeightErasureDecoder [DecidableEq ι]
    (P : DistProblem Con Obs ι) : P.minWeightErasureDecoder.IsMinWeight := by
  classical
  refine ⟨fun E f => ?_, fun E f e he => ?_⟩
  · change P.H *ᵥ (if hs : ∃ e : ι → F2, P.H *ᵥ e = P.H *ᵥ f then
      Function.argminOn (fun e => (F2.support e \ E).card) {e | P.H *ᵥ e = P.H *ᵥ f} hs else 0) =
      P.H *ᵥ f
    have hs : ∃ e : ι → F2, P.H *ᵥ e = P.H *ᵥ f := ⟨f, rfl⟩
    rw [dite_eq_left hs]
    exact Function.argminOn_mem (fun e => (F2.support e \ E).card) {e | P.H *ᵥ e = P.H *ᵥ f} hs
  · change (F2.support (if hs : ∃ e : ι → F2, P.H *ᵥ e = P.H *ᵥ f then
      Function.argminOn (fun e => (F2.support e \ E).card) {e | P.H *ᵥ e = P.H *ᵥ f} hs else 0) \
      E).card ≤ (F2.support e \ E).card
    have hs : ∃ e' : ι → F2, P.H *ᵥ e' = P.H *ᵥ f := ⟨f, rfl⟩
    rw [dite_eq_left hs]
    exact Function.argminOn_le (fun e => (F2.support e \ E).card) {e | P.H *ᵥ e = P.H *ᵥ f} he

/-- **Every erasure-aware minimum-weight decoder is erasure-cluster-halving**. -/
theorem IsMinWeight.isClusterHalving [DecidableEq ι] {dec : ErasureDecoder P}
    (hmin : dec.IsMinWeight) : dec.IsClusterHalving := by
  refine ⟨hmin.1, fun E f C hC hiso => ?_⟩
  set c : ι → F2 := dec.decode E (P.H *ᵥ f)
  set e : ι → F2 := f + c
  have heH : P.H *ᵥ e = 0 := by
    rw [show e = f + c from rfl, Matrix.mulVec_add, hmin.1 E f, F2.vec_add_self]
  have hrestr : P.H *ᵥ F2.restrict C e = 0 :=
    P.mulVec_eq_zero_of_component heH hiso
  set c' : ι → F2 := c + F2.restrict C e
  have hc'H : P.H *ᵥ c' = P.H *ᵥ f := by
    rw [show c' = c + F2.restrict C e from rfl, Matrix.mulVec_add, hmin.1 E f, hrestr, add_zero]
  have hle : (F2.support c \ E).card ≤ (F2.support c' \ E).card := hmin.2 E f c' hc'H
  set D : Finset ι := C \ E
  have hsplit : ∀ g : ι → F2,
      (F2.support g \ E).card =
        (∑ i ∈ D, if g i ≠ 0 ∧ i ∉ E then 1 else 0) +
          (∑ i ∈ Dᶜ, if g i ≠ 0 ∧ i ∉ E then 1 else 0) := by
    intro g
    have hfilt : F2.support g \ E = Finset.univ.filter fun i => g i ≠ 0 ∧ i ∉ E := by
      ext i; simp
    rw [hfilt, card_filter, sum_add_sum_compl D]
  have hcompl :
      (∑ i ∈ Dᶜ, if c i ≠ 0 ∧ i ∉ E then 1 else 0) =
        ∑ i ∈ Dᶜ, if c' i ≠ 0 ∧ i ∉ E then 1 else 0 := by
    refine sum_congr rfl fun i hi => ?_
    have hiD : i ∉ C \ E := mem_compl.1 hi
    by_cases hiE : i ∈ E
    · simp [hiE]
    · have hiC : i ∉ C := fun h => hiD (mem_sdiff.2 ⟨h, hiE⟩)
      simp [c', hiC, hiE]
  have hD_le :
      (∑ i ∈ D, if c i ≠ 0 ∧ i ∉ E then 1 else 0) ≤
        ∑ i ∈ D, if c' i ≠ 0 ∧ i ∉ E then 1 else 0 := by
    rw [hsplit c, hsplit c', hcompl] at hle
    omega
  have hc'_on_D :
      (∑ i ∈ D, if c' i ≠ 0 ∧ i ∉ E then 1 else 0) = (D ∩ F2.support f).card := by
    calc ∑ i ∈ D, (if c' i ≠ 0 ∧ i ∉ E then 1 else 0)
        = ∑ i ∈ D, (if f i ≠ 0 then 1 else 0) := by
          refine sum_congr rfl fun i hi => ?_
          obtain ⟨hiC, hiE⟩ := mem_sdiff.1 hi
          have hci : c' i = f i := by
            simp only [c', e, Pi.add_apply, F2.restrict_apply, hiC, ↓reduceIte]
            rw [add_left_comm, F2.add_self, add_zero]
          simp [hci, hiE]
      _ = (D.filter fun i => f i ≠ 0).card := (card_filter _ D).symm
      _ = (D ∩ F2.support f).card := by congr 1; ext i; simp
  have hsum_D :
      (∑ i ∈ D, if c i ≠ 0 ∧ i ∉ E then 1 else 0) + (D ∩ F2.support f).card = D.card := by
    have hcard_f : (D ∩ F2.support f).card = ∑ i ∈ D, if f i ≠ 0 then 1 else 0 := by
      rw [← card_filter]
      congr 1; ext i; simp
    rw [hcard_f, ← sum_add_distrib]
    calc ∑ i ∈ D, ((if c i ≠ 0 ∧ i ∉ E then 1 else 0) + if f i ≠ 0 then 1 else 0)
        = ∑ _i ∈ D, 1 := by
          refine sum_congr rfl fun i hi => ?_
          obtain ⟨hiC, hiE⟩ := mem_sdiff.1 hi
          simp only [hiE]
          have hei : e i ≠ 0 := F2.mem_support.1 (hC hiC)
          change f i + c i ≠ 0 at hei
          revert hei
          generalize f i = a
          generalize c i = b
          revert a b
          decide
      _ = D.card := by simp
  have hD_card : D.card ≤ 2 * (D ∩ F2.support f).card := by
    rw [hc'_on_D] at hD_le
    omega
  have hC_split : (C ∩ E).card + D.card = C.card := card_inter_add_card_sdiff C E
  omega

/-- If an erasure-cluster-halving decoder fails logically on an error `f` compatible with erasure
set `E` and unheralded Pauli fault set `F` (`supp f \ E ⊆ F`), then `P.adjGraph` contains a
connected cluster `C` of size at least `d` with `|C| ≤ |C ∩ E| + 2 * |(C \ E) ∩ F|`. -/
theorem IsClusterHalving.exists_erasureHalfFaulty_cluster_of_fail [DecidableEq ι]
    {dec : ErasureDecoder P} (hdec : dec.IsClusterHalving) {d : ℕ} (hd : P.DistGE d)
    {E F : Finset ι} {f : ι → F2} (hcompat : F2.support f \ E ⊆ F)
    (hfail : P.L *ᵥ (f + dec.decode E (P.H *ᵥ f)) ≠ 0) :
    ∃ C : Finset ι,
      d ≤ C.card ∧ P.adjGraph.IsConnectedFinset C ∧
      C.card ≤ (C ∩ E).card + 2 * ((C \ E) ∩ F).card := by
  set e : ι → F2 := f + dec.decode E (P.H *ᵥ f)
  have heLog : P.IsLogical e :=
    ⟨by rw [show e = f + dec.decode E (P.H *ᵥ f) from rfl, Matrix.mulVec_add, hdec.1 E f,
      F2.vec_add_self], hfail⟩
  obtain ⟨C, hC, hconn, hiso, hClog⟩ := P.exists_connected_logical_component heLog
  have hdC : d ≤ C.card := by
    have h := hd (F2.restrict C e) hClog
    rwa [F2.hammingNorm_restrict_of_subset hC] at h
  have hhalf := hdec.2 E f C hC hiso
  have hsub : (C \ E) ∩ F2.support f ⊆ (C \ E) ∩ F := by
    intro i hi
    obtain ⟨hiCE, hif⟩ := mem_inter.1 hi
    obtain ⟨hiC, hiE⟩ := mem_sdiff.1 hiCE
    exact mem_inter.2 ⟨hiCE, hcompat (mem_sdiff.2 ⟨hif, hiE⟩)⟩
  have hcard_le : ((C \ E) ∩ F2.support f).card ≤ ((C \ E) ∩ F).card := card_le_card hsub
  exact ⟨C, hdC, hconn, by omega⟩

end ErasureDecoder
