/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Decoding
import FTQCLean.ForMathlib.Combinatorics.ConnectedSetCount
import FTQCLean.FT.Counting.BadFamily
import FTQCLean.Stabilizer.CSS

/-!
# Binary distance problems, cluster-halving decoders, and Peierls percolation thresholds

This file establishes the unified decoding interface (`DistProblem`, `Decoder`, `IsMinWeight`,
`IsClusterHalving`, and their heralded-erasure counterparts) and proves the Peierls percolation
decoding threshold theorems for bounded-degree adjacency graphs and `(r, c)`-LDPC parity-check
matrices under local stochastic noise.

Given a binary distance problem `P = (H, L)` on coordinates `ι`, two distinct coordinates are
adjacent in the coordinate adjacency graph `P.adjGraph` if some row of `H` acts nontrivially on
both. When every row of `H` has weight at most `r` and every column has weight at most `c`, the
adjacency graph has maximum degree at most `(r - 1) * c`. Any vector `e` with `H *ᵥ e = 0` splits
across the connected components of `P.adjGraph` induced on `supp e`: each component restriction
`e|_C` also lies in `ker H`. Consequently:
* any logical operator `e` (`H *ᵥ e = 0`, `L *ᵥ e ≠ 0`) has a connected component `C` whose
  restriction `e|_C` is itself logical, hence `|C| ≥ d` whenever `P.DistGE d`;
* every minimum-weight syndrome decoder is *cluster-halving*: on every connected component `C` of
  the residual error `f + dec (H *ᵥ f)`, at least half of the coordinates of `C` lie in `supp f`
  (`|C| ≤ 2 * |C ∩ supp f|`).

Combining cluster-halving with the connected-set counting bound
(`SimpleGraph.card_connectedFinset_le`) and the abstract bad-family Peierls bounds
(`BadFamily.prob_exists_halfFaulty_le`, `BadFamily.prob_exists_erasureHalfFaulty_le`) yields
explicit non-asymptotic exponential suppression of logical failure probability both for pure local
stochastic Pauli noise below `p₀ = (2 * e * Δ) ^ (-2)` and for joint heralded-erasure and Pauli
noise below `e * Δ * (p_E + 2 * √p_P) < 1`. Finally, `CSSCode.xDistProblem` and
`CSSCode.zDistProblem` specialize the interface to CSS codes.

Sources:
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead* (`1310.2984v3`),
  Section 3 and Theorem 3;
* H. Zhou et al., *Algorithmic Fault Tolerance for Fast Quantum Computing* (`2406.17653v2`),
  SI Theorem 10;
* Z. He, Q. T. Nguyen, C. A. Pattison, *Composable fault tolerance* (`2508.08246v2`),
  Section 5.

## Main definitions

* `F2.support`, `F2.indicator`, `F2.restrict`: support, indicator, and restriction of binary
  vectors.
* `DistProblem Con Obs ι`: binary linear distance problem with check matrix `H` and observable
  matrix `L`.
* `DistProblem.IsLogical`, `DistProblem.DistGE`, `DistProblem.adjGraph`: nontrivial logical
  operators, distance predicate, and coordinate adjacency graph.
* `Decoder P`, `Decoder.IsConsistent`, `Decoder.IsMinWeight`, `Decoder.IsClusterHalving`:
  syndrome decoders and the cluster-halving property.
* `ErasureDecoder P`, `ErasureDecoder.IsConsistent`, `ErasureDecoder.IsMinWeight`,
  `ErasureDecoder.IsClusterHalving`: heralded-erasure syndrome decoders.
* `SimpleGraph.connectedClustersGE`: the family of connected finsets of size at least `d`.
* `CSSCode.xDistProblem`, `CSSCode.zDistProblem`: `X`- and `Z`-error distance problems of a CSS
  code.

## Main statements

* `DistProblem.degree_adjGraph_le`: `(r, c)`-LDPC degree bound `Δ ≤ (r - 1) * c`.
* `DistProblem.mulVec_eq_zero_of_component`: connected-component kernel splitting lemma.
* `DistProblem.exists_connected_logical_component`: every logical operator has a connected logical
  component.
* `DistProblem.hammingNorm_swap`: swapping a correction on a cluster `C` of the residual changes
  its weight by `2 |C ∩ supp f| - |C|`.
* `Decoder.IsMinWeight.isClusterHalving`: every minimum-weight decoder is cluster-halving.
* `Decoder.IsClusterHalving.exists_halfFaulty_cluster_of_fail`: logical failure yields a
  half-faulty connected cluster of size at least `d`.
* `ErasureDecoder.IsMinWeight.isClusterHalving`,
  `ErasureDecoder.IsClusterHalving.exists_erasureHalfFaulty_cluster_of_fail`: heralded-erasure
  counterparts.
* `SimpleGraph.prob_exists_halfFaulty_connected_le`: graph Peierls percolation bound (pure Pauli).
* `SimpleGraph.prob_exists_erasureHalfFaulty_connected_le`: graph Peierls percolation bound with
  heralded erasures (`e * Δ * (p_E + 2 * √p_P) < 1`).
* `Decoder.IsClusterHalving.prob_logicalFail_le`,
  `Decoder.IsClusterHalving.prob_logicalFail_le_of_ldpc`: Gottesman Theorem 3 logical failure
  probability bound.
* `ErasureDecoder.IsClusterHalving.prob_logicalFail_le`,
  `ErasureDecoder.IsClusterHalving.prob_logicalFail_le_of_ldpc`: heralded-erasure logical failure
  probability bound.
* `CSSCode.distGE_xDistProblem_iff`, `CSSCode.distGE_zDistProblem_iff`,
  `CSSCode.prob_xLogicalFail_le_of_ldpc`, `CSSCode.prob_zLogicalFail_le_of_ldpc`: CSS code
  specializations.
-/

open Finset Matrix

/-! ### Supports, indicators, and restrictions of binary vectors -/

namespace F2

variable {ι : Type*}

/-- The support of a binary vector `f : ι → F2`: the finset of coordinates where `f` is nonzero. -/
def support [Fintype ι] (f : ι → F2) : Finset ι :=
  Finset.univ.filter fun i => f i ≠ 0

@[simp]
theorem mem_support [Fintype ι] {f : ι → F2} {i : ι} : i ∈ support f ↔ f i ≠ 0 := by
  simp [support]

theorem mem_support_iff_eq_one [Fintype ι] {f : ι → F2} {i : ι} : i ∈ support f ↔ f i = 1 := by
  rw [mem_support]
  exact ⟨F2.eq_one_of_ne_zero, fun h => h ▸ one_ne_zero⟩

@[simp]
theorem card_support [Fintype ι] (f : ι → F2) : (support f).card = hammingNorm f :=
  rfl

/-- The indicator vector `ι → F2` of a finset `S : Finset ι`. -/
def indicator [DecidableEq ι] (S : Finset ι) : ι → F2 :=
  fun i => if i ∈ S then 1 else 0

@[simp]
theorem indicator_apply [DecidableEq ι] (S : Finset ι) (i : ι) :
    indicator S i = if i ∈ S then 1 else 0 :=
  rfl

@[simp]
theorem support_indicator [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    support (indicator S) = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

@[simp]
theorem indicator_support [Fintype ι] [DecidableEq ι] (f : ι → F2) :
    indicator (support f) = f := by
  funext i
  by_cases hi : f i = 0
  · simp [hi]
  · simp [F2.eq_one_of_ne_zero hi]

/-- The indicator of a symmetric difference is the sum of the indicators. -/
theorem indicator_symmDiff [DecidableEq ι] (A B : Finset ι) :
    indicator (symmDiff A B) = indicator A + indicator B := by
  funext i
  simp only [Pi.add_apply, indicator_apply, Finset.mem_symmDiff]
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB, CharTwo.add_self_eq_zero]

@[simp]
theorem hammingNorm_indicator [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    hammingNorm (indicator S) = S.card := by
  rw [← card_support, support_indicator]

/-- Restriction of a binary vector `f : ι → F2` to a finset `C : Finset ι`, zeroing coordinates
outside `C`. -/
def restrict [DecidableEq ι] (C : Finset ι) (f : ι → F2) : ι → F2 :=
  fun i => if i ∈ C then f i else 0

@[simp]
theorem restrict_apply [DecidableEq ι] (C : Finset ι) (f : ι → F2) (i : ι) :
    restrict C f i = if i ∈ C then f i else 0 :=
  rfl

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

/-! ### Graph Peierls percolation threshold theorems -/

/-- Threshold reformulation: `p < ((2 * e * Δ) ^ 2)⁻¹` with `0 ≤ p` and `1 ≤ Δ` implies the
Peierls convergence condition `2 * e * Δ * √p < 1`. -/
theorem two_mul_exp_mul_sqrt_lt_one_of_lt_inv_sq {Δ : ℕ} {p : ℝ} (hΔ1 : 1 ≤ Δ) (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹) :
    2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1 := by
  have hΔ_pos : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
  have hc_pos : 0 < 2 * Real.exp 1 * (Δ : ℝ) := by positivity
  have hsq : (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hp0, one_pow]
    have hinv : p * (2 * Real.exp 1 * (Δ : ℝ)) ^ 2 < 1 := by
      have h := mul_lt_mul_of_pos_right hp (pow_pos hc_pos 2)
      rwa [inv_mul_cancel₀ (pow_ne_zero 2 hc_pos.ne')] at h
    linarith
  nlinarith [mul_nonneg hc_pos.le (Real.sqrt_nonneg p)]

/-- Below the convergence condition of the Peierls bound the error rate is at most `1`. -/
theorem le_one_of_two_mul_exp_mul_sqrt_lt_one {Δ : ℕ} {p : ℝ} (hΔ1 : 1 ≤ Δ)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) : p ≤ 1 := by
  have hΔ : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hc : (1 : ℝ) ≤ 2 * Real.exp 1 * (Δ : ℝ) := by nlinarith
  exact Real.sqrt_le_one.1 ((le_mul_of_one_le_left (Real.sqrt_nonneg p) hc).trans hr.le)

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- The family of connected finsets in `G` of cardinality at least `d`. -/
def connectedClustersGE (G : SimpleGraph V) (d : ℕ) [DecidablePred G.IsConnectedFinset] :
    Finset (Finset V) :=
  Finset.univ.filter fun C => d ≤ C.card ∧ G.IsConnectedFinset C

@[simp]
theorem mem_connectedClustersGE {G : SimpleGraph V} {d : ℕ}
    [DecidablePred G.IsConnectedFinset] {C : Finset V} :
    C ∈ G.connectedClustersGE d ↔ d ≤ C.card ∧ G.IsConnectedFinset C := by
  simp [connectedClustersGE]

/-- The connected clusters of size exactly `s ≥ d` number at most `|V| / (d e Δ) (e Δ)^s`.
Each cluster was counted once for each of its `s ≥ d` possible roots. -/
theorem card_connectedClustersGE_filter_card_le_div_dist (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ d : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd1 : 1 ≤ d)
    [DecidablePred G.IsConnectedFinset] {s : ℕ} (hds : d ≤ s) :
    (#((G.connectedClustersGE d).filter fun C => C.card = s) : ℝ) ≤
      (Fintype.card V : ℝ) / d / (Real.exp 1 * (Δ : ℝ)) * (Real.exp 1 * (Δ : ℝ)) ^ s := by
  have hfilt :
      ((G.connectedClustersGE d).filter fun C => C.card = s) =
        Finset.univ.filter fun C : Finset V => C.card = s ∧ G.IsConnectedFinset C := by
    ext C
    simp only [mem_filter, mem_connectedClustersGE, mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hconn⟩, hcard⟩
      exact ⟨hcard, hconn⟩
    · rintro ⟨hcard, hconn⟩
      exact ⟨⟨hcard.symm ▸ hds, hconn⟩, hcard⟩
  rw [hfilt]
  have hlam_pos : 0 < Real.exp 1 * (Δ : ℝ) := by
    have : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
    positivity
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs : 1 ≤ s := hd1.trans hds
  apply le_of_mul_le_mul_left _ hd
  calc
    _ ≤ (s : ℝ) * (#{C : Finset V | C.card = s ∧ G.IsConnectedFinset C} : ℝ) := by
      gcongr
    _ ≤ (Fintype.card V : ℝ) * (Real.exp 1 * Δ) ^ (s - 1) :=
      G.mul_card_connectedFinset_le hΔ s
    _ = _ := by
      conv_rhs => rw [← Nat.sub_add_cancel hs, pow_succ']
      field_simp

/-- The connected clusters of size exactly `s ≥ d` number at most `|V| / (e Δ) (e Δ)^s`. -/
theorem card_connectedClustersGE_filter_card_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ d : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd1 : 1 ≤ d)
    [DecidablePred G.IsConnectedFinset] {s : ℕ} (hds : d ≤ s) :
    (#((G.connectedClustersGE d).filter fun C => C.card = s) : ℝ) ≤
      (Fintype.card V : ℝ) / (Real.exp 1 * (Δ : ℝ)) * (Real.exp 1 * (Δ : ℝ)) ^ s := by
  refine (G.card_connectedClustersGE_filter_card_le_div_dist hΔ hΔ1 hd1 hds).trans ?_
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  gcongr
  exact div_le_self (by positivity) hd

/-- Sum a fixed-witness estimate over all connected sets of size at least `d`. The
per-set estimate may come from a weighted decoder and need not be a cardinality event. -/
theorem sum_connectedClustersGE_le (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidablePred G.IsConnectedFinset] {Δ d : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd : 1 ≤ d)
    {f : Finset V → ℝ} {q : ℝ} (hq : 0 ≤ q) (hr : Real.exp 1 * Δ * q < 1)
    (hf : ∀ C ∈ G.connectedClustersGE d, f C ≤ q ^ C.card) :
    ∑ C ∈ G.connectedClustersGE d, f C ≤
      (Fintype.card V : ℝ) / (Real.exp 1 * Δ) *
        (Real.exp 1 * Δ * q) ^ d / (1 - Real.exp 1 * Δ * q) :=
  BadFamily.sum_cluster_le_geom _ hq (by positivity) (by positivity) hr hf
    (fun _ hs => G.card_connectedClustersGE_filter_card_le hΔ hΔ1 hd hs)
    (fun _ hC => (mem_connectedClustersGE.mp hC).1)

/-- **Integer half-distance Peierls bound.** Group witnesses by the number of
faults they require. Both sizes `2 k - 1` and `2 k` cost at least `k` faults.
This retains the ceiling in the exponent, even when the distance is odd. -/
theorem sum_connectedClustersGE_le_half (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidablePred G.IsConnectedFinset] {Δ d : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd : 1 ≤ d)
    {f : Finset V → ℝ} {q : ℝ} (hq : 0 ≤ q) (hr : (Real.exp 1 * Δ) ^ 2 * q < 1)
    (hf : ∀ C ∈ G.connectedClustersGE d, f C ≤ q ^ ((C.card + 1) / 2)) :
    ∑ C ∈ G.connectedClustersGE d, f C ≤
      (Fintype.card V : ℝ) / d / (Real.exp 1 * Δ) * (1 + 1 / (Real.exp 1 * Δ)) *
        ((Real.exp 1 * Δ) ^ 2 * q) ^ ((d + 1) / 2) / (1 - (Real.exp 1 * Δ) ^ 2 * q) := by
  classical
  let S := G.connectedClustersGE d
  let lam := Real.exp 1 * Δ
  let A := (Fintype.card V : ℝ) / d / lam
  have hlam : 0 < lam := mul_pos (Real.exp_pos _) (by exact_mod_cast hΔ1)
  have hA : 0 ≤ A := by unfold A; positivity
  have count (s : ℕ) : (#(S.filter fun C => C.card = s) : ℝ) ≤ A * lam ^ s := by
    by_cases hs : d ≤ s
    · exact G.card_connectedClustersGE_filter_card_le_div_dist hΔ hΔ1 hd hs
    have hempty : (S.filter fun C => C.card = s) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro C hC
      obtain ⟨hc, rfl⟩ := mem_filter.mp hC
      exact hs (mem_connectedClustersGE.mp hc).1
    rw [hempty, card_empty, Nat.cast_zero]
    positivity
  refine BadFamily.sum_by_size_le_geom S (fun C => (C.card + 1) / 2) hq
    (by positivity) (by positivity) hr hf ?_ ?_
  · intro k hk
    have sub : (S.filter fun C => (C.card + 1) / 2 = k) ⊆
        (S.filter fun C => C.card = 2 * k) ∪ (S.filter fun C => C.card = 2 * k - 1) := by
      intro C hC
      obtain ⟨hc, he⟩ := mem_filter.mp hC
      simp only [mem_union, mem_filter, hc, true_and]
      omega
    calc
      _ ≤ (#(S.filter fun C => C.card = 2 * k) : ℝ) +
          (#(S.filter fun C => C.card = 2 * k - 1) : ℝ) := by
        exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
      _ ≤ A * lam ^ (2 * k) + A * lam ^ (2 * k - 1) := add_le_add (count _) (count _)
      _ = A * (1 + 1 / lam) * (lam ^ 2) ^ k := by
        rw [← pow_mul, pow_sub₀ _ hlam.ne' (by omega : 1 ≤ 2 * k), pow_one]
        ring
  · intro C hC
    have := (mem_connectedClustersGE.mp hC).1
    omega

/-- Strengthened graph Peierls bound (Gottesman, arXiv:1310.2984, Theorem 3).
Keeping the root multiplicity saves a factor of the minimum witness size `d`. -/
theorem prob_exists_halfFaulty_connected_le_div_dist [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidablePred G.IsConnectedFinset] {Δ d : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd1 : 1 ≤ d)
    {w : Finset V → ℝ} {p : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧ C.card ≤ 2 * (C ∩ Φ).card,
        w Φ ≤
      (Fintype.card V : ℝ) / d / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by
  have hp1 := le_one_of_two_mul_exp_mul_sqrt_lt_one hΔ1 hr
  have hmul :
      2 * (Real.exp 1 * (Δ : ℝ)) * Real.sqrt p = 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p := by
    ring
  have hsum_eq :
      (∑ Φ with ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧ C.card ≤ 2 * (C ∩ Φ).card,
          w Φ) =
        ∑ Φ with ∃ C ∈ G.connectedClustersGE d, C.card ≤ 2 * (C ∩ Φ).card, w Φ := by
    refine sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp only [mem_filter, mem_univ, true_and, mem_connectedClustersGE, and_assoc]
  rw [hsum_eq, ← hmul]
  exact BadFamily.prob_exists_halfFaulty_le h (G.connectedClustersGE d) hp1 (by positivity)
    (by positivity) (hmul.symm ▸ hr)
    (fun s hds => G.card_connectedClustersGE_filter_card_le_div_dist hΔ hΔ1 hd1 hds)
    (fun C hC => (mem_connectedClustersGE.1 hC).1)

/-- **Graph Peierls percolation bound (pure Pauli noise)** (Gottesman `1310.2984v3`, Theorem 3;
Zhou et al. `2406.17653v2`, SI Theorem 10): in a graph `G` of maximum degree at most `Δ ≥ 1`,
under local stochastic noise of uniform rate `p` with `2 * e * Δ * √p < 1`, the probability that
some connected cluster of size at least `d ≥ 1` has at least half of its vertices faulty is at
most `(|V| / (e * Δ)) * (2 * e * Δ * √p) ^ d / (1 - 2 * e * Δ * √p)`. -/
theorem prob_exists_halfFaulty_connected_le [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidablePred G.IsConnectedFinset] {Δ d : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd1 : 1 ≤ d)
    {w : Finset V → ℝ} {p : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧ C.card ≤ 2 * (C ∩ Φ).card,
        w Φ ≤
      (Fintype.card V : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by
  refine (G.prob_exists_halfFaulty_connected_le_div_dist hΔ hΔ1 hd1 h hr).trans ?_
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hden := sub_pos.mpr hr
  gcongr
  exact div_le_self (by positivity) hd

/-- **Graph Peierls percolation bound with heralded erasures**: in a graph `G` of maximum degree
at most `Δ ≥ 1`, under joint local stochastic erasure–Pauli noise with rates `pE` and `pP`
satisfying `e * Δ * (pE + 2 * √pP) < 1`, the probability that some connected cluster `C` of size
at least `d ≥ 1` satisfies `|C| ≤ |C ∩ E| + 2 * |(C \ E) ∩ F|` is at most
`(|V| / (e * Δ)) * (e * Δ * (pE + 2 * √pP)) ^ d / (1 - e * Δ * (pE + 2 * √pP))`. -/
theorem prob_exists_erasureHalfFaulty_connected_le [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidablePred G.IsConnectedFinset] {Δ d : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd1 : 1 ≤ d)
    {w : Finset (Bool × V) → ℝ} {pE pP : ℝ}
    (h : IsLocalStochastic w (erasurePauliRate pE pP))
    (hr : Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP) < 1) :
    ∑ Φ with ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧
        C.card ≤ (C ∩ erasureSet Φ).card + 2 * ((C \ erasureSet Φ) ∩ pauliSet Φ).card,
        w Φ ≤
      (Fintype.card V : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP)) ^ d /
        (1 - Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP)) := by
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    have hpE0 : 0 ≤ pE := h.rate_nonneg (false, v₀)
    have hpP0 : 0 ≤ pP := h.rate_nonneg (true, v₀)
    have hpP1 : pP ≤ 1 := by
      have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hΔ_ge1 : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
      have hlam_ge1 : (1 : ℝ) ≤ Real.exp 1 * (Δ : ℝ) := by nlinarith
      have hsqrt_le : Real.sqrt pP ≤ 1 := by nlinarith [Real.sqrt_nonneg pP]
      have hsq : (Real.sqrt pP) ^ 2 ≤ 1 ^ 2 := by nlinarith [Real.sqrt_nonneg pP]
      rwa [Real.sq_sqrt hpP0, one_pow] at hsq
    have hsum_eq :
        (∑ Φ with ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧
            C.card ≤ (C ∩ erasureSet Φ).card + 2 * ((C \ erasureSet Φ) ∩ pauliSet Φ).card,
            w Φ) =
          ∑ Φ with ∃ C ∈ G.connectedClustersGE d,
            C.card ≤ (C ∩ erasureSet Φ).card + 2 * ((C \ erasureSet Φ) ∩ pauliSet Φ).card,
            w Φ := by
      refine sum_congr ?_ fun _ _ => rfl
      ext Φ
      simp only [mem_filter, mem_univ, true_and, mem_connectedClustersGE, and_assoc]
    rw [hsum_eq]
    exact BadFamily.prob_exists_erasureHalfFaulty_le h (G.connectedClustersGE d) hpE0 hpP0 hpP1
      (by positivity) (by positivity) hr
      (fun s hds => G.card_connectedClustersGE_filter_card_le hΔ hΔ1 hd1 hds)
      (fun C hC => (mem_connectedClustersGE.1 hC).1)
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hempty :
        (Finset.univ.filter fun Φ : Finset (Bool × V) =>
          ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧
            C.card ≤ (C ∩ erasureSet Φ).card + 2 * ((C \ erasureSet Φ) ∩ pauliSet Φ).card) = ∅ := by
      rw [filter_eq_empty_iff]
      intro Φ _ ⟨C, hdC, _, _⟩
      have hC0 : C = ∅ := eq_empty_of_isEmpty C
      rw [hC0, card_empty] at hdC
      omega
    rw [hempty, sum_empty, Fintype.card_eq_zero, Nat.cast_zero, zero_div, zero_mul, zero_div]

end SimpleGraph

/-! ### Decoding threshold theorems for binary distance problems -/

namespace Decoder

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
variable {P : DistProblem Con Obs ι}

/-- **Gottesman (`1310.2984v3`) Theorem 3**: for any binary distance problem `P` of distance at
least `d ≥ 1` whose adjacency graph has maximum degree at most `Δ ≥ 1`, any cluster-halving
decoder `dec`, and any local stochastic noise `w` of uniform rate `p` with `2 * e * Δ * √p < 1`,
the logical decoding failure probability is at most
`(|ι| / (e * Δ)) * (2 * e * Δ * √p) ^ d / (1 - 2 * e * Δ * √p)`. -/
theorem IsClusterHalving.prob_logicalFail_le {dec : Decoder P} (hdec : dec.IsClusterHalving)
    {Δ d : ℕ} (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {w : Finset ι → ℝ} {p : ℝ}
    (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by
  let _ := Classical.decPred P.adjGraph.IsConnectedFinset
  calc ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ
      ≤ ∑ Φ with ∃ C : Finset ι, d ≤ C.card ∧ P.adjGraph.IsConnectedFinset C ∧
          C.card ≤ 2 * (C ∩ Φ).card, w Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ
        have hfail : P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0 :=
          (mem_filter.1 hΦ).2
        obtain ⟨C, hdC, hconn, hhalf⟩ := hdec.exists_halfFaulty_cluster_of_fail hd hfail
        rw [F2.support_indicator] at hhalf
        exact mem_filter.2 ⟨mem_univ Φ, C, hdC, hconn, hhalf⟩
    _ ≤ (Fintype.card ι : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
          (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
          (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) :=
        P.adjGraph.prob_exists_halfFaulty_connected_le hΔ hΔ1 hd1 h hr

/-- **LDPC specialization of Gottesman Theorem 3**: if `P.H` has row weights at most `r` and
column weights at most `c` with `1 ≤ (r - 1) * c`, then any cluster-halving decoder achieves
exponential suppression of logical failure below `2 * e * (r - 1) * c * √p < 1`. -/
theorem IsClusterHalving.prob_logicalFail_le_of_ldpc {dec : Decoder P}
    (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (P.H.row k) ≤ r) (hcol : ∀ i, hammingNorm (P.H.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : P.DistGE d) (hd1 : 1 ≤ d) {w : Finset ι → ℝ} {p : ℝ}
    (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ)) *
        (2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p) :=
  hdec.prob_logicalFail_le (P.degree_adjGraph_le hrow hcol) hrc hd hd1 h hr

/-- Minimum-weight decoders satisfy the Gottesman Theorem 3 Peierls logical failure bound. -/
theorem IsMinWeight.prob_logicalFail_le {dec : Decoder P} (hmin : dec.IsMinWeight)
    {Δ d : ℕ} (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {w : Finset ι → ℝ} {p : ℝ}
    (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) :=
  hmin.isClusterHalving.prob_logicalFail_le hΔ hΔ1 hd hd1 h hr

end Decoder

namespace ErasureDecoder

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] [DecidableEq ι]
variable {P : DistProblem Con Obs ι}

/-- **Heralded-erasure Peierls decoding threshold theorem**: for any binary distance problem `P`
of distance at least `d ≥ 1` whose adjacency graph has maximum degree at most `Δ ≥ 1`, any
erasure-cluster-halving decoder `dec` (in particular any erasure-aware minimum-weight decoder),
and any joint local stochastic erasure–Pauli noise `w` with rates `pE, pP` satisfying
`e * Δ * (pE + 2 * √pP) < 1`, the probability that there exists a compatible error realization
causing a logical decoding failure is at most
`(|ι| / (e * Δ)) * (e * Δ * (pE + 2 * √pP)) ^ d / (1 - e * Δ * (pE + 2 * √pP))`. -/
theorem IsClusterHalving.prob_logicalFail_le {dec : ErasureDecoder P}
    (hdec : dec.IsClusterHalving) {Δ d : ℕ}
    (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {w : Finset (Bool × ι) → ℝ} {pE pP : ℝ}
    (h : IsLocalStochastic w (erasurePauliRate pE pP))
    (hr : Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP) < 1) :
    ∑ Φ with ∃ f : ι → F2,
        F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
        P.L *ᵥ (f + dec.decode (erasureSet Φ) (P.H *ᵥ f)) ≠ 0, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP)) ^ d /
        (1 - Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP)) := by
  let _ := Classical.decPred P.adjGraph.IsConnectedFinset
  calc ∑ Φ with ∃ f : ι → F2,
          F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
          P.L *ᵥ (f + dec.decode (erasureSet Φ) (P.H *ᵥ f)) ≠ 0, w Φ
      ≤ ∑ Φ with ∃ C : Finset ι, d ≤ C.card ∧ P.adjGraph.IsConnectedFinset C ∧
          C.card ≤ (C ∩ erasureSet Φ).card + 2 * ((C \ erasureSet Φ) ∩ pauliSet Φ).card,
          w Φ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ
        obtain ⟨f, hcompat, hfail⟩ := (mem_filter.1 hΦ).2
        obtain ⟨C, hdC, hconn, hhalf⟩ :=
          hdec.exists_erasureHalfFaulty_cluster_of_fail hd hcompat hfail
        exact mem_filter.2 ⟨mem_univ Φ, C, hdC, hconn, hhalf⟩
    _ ≤ (Fintype.card ι : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
          (Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP)) ^ d /
          (1 - Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP)) :=
        P.adjGraph.prob_exists_erasureHalfFaulty_connected_le hΔ hΔ1 hd1 h hr

/-- **LDPC specialization of the heralded-erasure Peierls decoding threshold theorem**. -/
theorem IsClusterHalving.prob_logicalFail_le_of_ldpc {dec : ErasureDecoder P}
    (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (P.H.row k) ≤ r) (hcol : ∀ i, hammingNorm (P.H.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : P.DistGE d) (hd1 : 1 ≤ d)
    {w : Finset (Bool × ι) → ℝ} {pE pP : ℝ}
    (h : IsLocalStochastic w (erasurePauliRate pE pP))
    (hr : Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * (pE + 2 * Real.sqrt pP) < 1) :
    ∑ Φ with ∃ f : ι → F2,
        F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
        P.L *ᵥ (f + dec.decode (erasureSet Φ) (P.H *ᵥ f)) ≠ 0, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ)) *
        (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * (pE + 2 * Real.sqrt pP)) ^ d /
        (1 - Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * (pE + 2 * Real.sqrt pP)) :=
  hdec.prob_logicalFail_le (P.degree_adjGraph_le hrow hcol) hrc hd hd1 h hr

/-- Erasure-aware minimum-weight decoders satisfy the heralded-erasure Peierls logical failure
bound. -/
theorem IsMinWeight.prob_logicalFail_le {dec : ErasureDecoder P} (hmin : dec.IsMinWeight)
    {Δ d : ℕ} (hΔ : ∀ v, (P.adjGraph.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {w : Finset (Bool × ι) → ℝ} {pE pP : ℝ}
    (h : IsLocalStochastic w (erasurePauliRate pE pP))
    (hr : Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP) < 1) :
    ∑ Φ with ∃ f : ι → F2,
        F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
        P.L *ᵥ (f + dec.decode (erasureSet Φ) (P.H *ᵥ f)) ≠ 0, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP)) ^ d /
        (1 - Real.exp 1 * (Δ : ℝ) * (pE + 2 * Real.sqrt pP)) :=
  hmin.isClusterHalving.prob_logicalFail_le hΔ hΔ1 hd hd1 h hr

end ErasureDecoder

/-! ### CSS code specialization -/

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-- A canonical binary matrix whose kernel equals `C.C_X`, obtained as a generator matrix of
`C.C_X.dual`. -/
noncomputable def xLogicalMatrix (C : CSSCode ι) :
    Matrix (Fin (Module.finrank F2 C.C_X.dual)) ι F2 :=
  (LinearCode.exists_generator C.C_X.dual).choose

/-- A vector is annihilated by `C.xLogicalMatrix` if and only if it is an `X`-stabilizer of `C`. -/
theorem xLogicalMatrix_mulVec_eq_zero_iff (C : CSSCode ι) (x : ι → F2) :
    C.xLogicalMatrix *ᵥ x = 0 ↔ x ∈ C.C_X := by
  have hgen : LinearCode.ofGenerator C.xLogicalMatrix = C.C_X.dual :=
    (LinearCode.exists_generator C.C_X.dual).choose_spec.2
  have hchk : LinearCode.ofCheck C.xLogicalMatrix = C.C_X := by
    rw [← LinearCode.dual_ofGenerator, hgen, LinearCode.dual_dual]
  rw [← LinearCode.mem_ofCheck, hchk]

/-- The binary distance problem for `X`-type errors of a CSS code `C` equipped with a `Z`-check
matrix `HZ : Matrix ρZ ι F2`. Its check matrix is `HZ` and its observable matrix vanishes on a
vector if and only if that vector belongs to `C.C_X`. -/
noncomputable def xDistProblem {ρZ : Type*} [Fintype ρZ] (C : CSSCode ι)
    (HZ : Matrix ρZ ι F2) : DistProblem ρZ (Fin (Module.finrank F2 C.C_X.dual)) ι where
  H := HZ
  L := C.xLogicalMatrix

/-- The binary distance problem for `Z`-type errors of a CSS code `C` equipped with an `X`-check
matrix `HX : Matrix ρX ι F2`. Its check matrix is `HX` and its observable matrix vanishes on a
vector if and only if that vector belongs to `C.C_Z`. -/
noncomputable def zDistProblem {ρX : Type*} [Fintype ρX] (C : CSSCode ι)
    (HX : Matrix ρX ι F2) : DistProblem ρX (Fin (Module.finrank F2 C.C_Z.dual)) ι :=
  C.dual.xDistProblem HX

@[simp]
theorem xDistProblem_H {ρZ : Type*} [Fintype ρZ] (C : CSSCode ι) (HZ : Matrix ρZ ι F2) :
    (C.xDistProblem HZ).H = HZ :=
  rfl

@[simp]
theorem zDistProblem_H {ρX : Type*} [Fintype ρX] (C : CSSCode ι) (HX : Matrix ρX ι F2) :
    (C.zDistProblem HX).H = HX :=
  rfl

theorem xDistProblem_L_mulVec_eq_zero_iff {ρZ : Type*} [Fintype ρZ] (C : CSSCode ι)
    (HZ : Matrix ρZ ι F2) (x : ι → F2) :
    (C.xDistProblem HZ).L *ᵥ x = 0 ↔ x ∈ C.C_X :=
  C.xLogicalMatrix_mulVec_eq_zero_iff x

theorem zDistProblem_L_mulVec_eq_zero_iff {ρX : Type*} [Fintype ρX] (C : CSSCode ι)
    (HX : Matrix ρX ι F2) (z : ι → F2) :
    (C.zDistProblem HX).L *ᵥ z = 0 ↔ z ∈ C.C_Z :=
  C.dual.xLogicalMatrix_mulVec_eq_zero_iff z

/-- When the rows of `HZ` generate `C.C_Z`, the nontrivial logical operators of `C.xDistProblem HZ`
are precisely the vectors in `C.C_Z.dual \ C.C_X`. -/
theorem isLogical_xDistProblem_iff {ρZ : Type*} [Fintype ρZ] (C : CSSCode ι)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z) (x : ι → F2) :
    (C.xDistProblem HZ).IsLogical x ↔ x ∈ C.C_Z.dual ∧ x ∉ C.C_X := by
  have hchk : LinearCode.ofCheck HZ = C.C_Z.dual := by
    rw [← LinearCode.dual_ofGenerator, hZ]
  rw [DistProblem.IsLogical, xDistProblem_H, ne_eq, xDistProblem_L_mulVec_eq_zero_iff,
    ← LinearCode.mem_ofCheck, hchk]

/-- When the rows of `HX` generate `C.C_X`, the nontrivial logical operators of `C.zDistProblem HX`
are precisely the vectors in `C.C_X.dual \ C.C_Z`. -/
theorem isLogical_zDistProblem_iff {ρX : Type*} [Fintype ρX] (C : CSSCode ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X) (z : ι → F2) :
    (C.zDistProblem HX).IsLogical z ↔ z ∈ C.C_X.dual ∧ z ∉ C.C_Z :=
  C.dual.isLogical_xDistProblem_iff hX z

/-- When the rows of `HZ` generate `C.C_Z`, the distance predicate of `C.xDistProblem HZ` coincides
with `C.XDistGE`. -/
theorem distGE_xDistProblem_iff {ρZ : Type*} [Fintype ρZ] (C : CSSCode ι)
    {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z) (d : ℕ) :
    (C.xDistProblem HZ).DistGE d ↔ C.XDistGE d := by
  simp only [DistProblem.DistGE, isLogical_xDistProblem_iff C hZ, XDistGE]
  constructor
  · intro h x hx hlt
    by_contra hnot
    exact absurd (h x ⟨hx, hnot⟩) (not_le.2 hlt)
  · intro h x ⟨hx, hnot⟩
    by_contra hlt
    exact hnot (h x hx (not_le.1 hlt))

/-- When the rows of `HX` generate `C.C_X`, the distance predicate of `C.zDistProblem HX` coincides
with `C.ZDistGE`. -/
theorem distGE_zDistProblem_iff {ρX : Type*} [Fintype ρX] (C : CSSCode ι)
    {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X) (d : ℕ) :
    (C.zDistProblem HX).DistGE d ↔ C.ZDistGE d :=
  C.dual.distGE_xDistProblem_iff hX d

/-- Check-matrix specialization: `((ofCheck HX HZ h).xDistProblem HZ).DistGE d ↔ XDistGE d`. -/
theorem distGE_xDistProblem_ofCheck_iff {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (h : HX * HZᵀ = 0) (d : ℕ) :
    ((ofCheck HX HZ h).xDistProblem HZ).DistGE d ↔ (ofCheck HX HZ h).XDistGE d :=
  (ofCheck HX HZ h).distGE_xDistProblem_iff rfl d

/-- Check-matrix specialization: `((ofCheck HX HZ h).zDistProblem HX).DistGE d ↔ ZDistGE d`. -/
theorem distGE_zDistProblem_ofCheck_iff {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (h : HX * HZᵀ = 0) (d : ℕ) :
    ((ofCheck HX HZ h).zDistProblem HX).DistGE d ↔ (ofCheck HX HZ h).ZDistGE d :=
  (ofCheck HX HZ h).distGE_zDistProblem_iff rfl d

/-- **CSS LDPC `X`-error decoding threshold**: for a CSS code `C` with `Z`-check matrix `HZ`
generating `C.C_Z`, `X`-distance at least `d ≥ 1`, row weights at most `r`, and column weights at
most `c` (`1 ≤ (r - 1) * c`), any cluster-halving decoder fails logically
(`f + dec (HZ *ᵥ f) ∉ C_X`) under local stochastic `X`-error noise of rate `p` with
`2 * e * (r - 1) * c * √p < 1` with probability at most the Peierls bound. -/
theorem prob_xLogicalFail_le_of_ldpc [DecidableEq ι] {ρZ : Type*} [Fintype ρZ] (C : CSSCode ι)
    [DecidablePred (· ∈ C.C_X)] {HZ : Matrix ρZ ι F2} (hZ : LinearCode.ofGenerator HZ = C.C_Z)
    {dec : Decoder (C.xDistProblem HZ)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcol : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : C.XDistGE d) (hd1 : 1 ≤ d) {w : Finset ι → ℝ} {p : ℝ}
    (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with F2.indicator Φ + dec.decode (HZ *ᵥ F2.indicator Φ) ∉ C.C_X, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ)) *
        (2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p) := by
  have hsum_eq :
      (∑ Φ with F2.indicator Φ + dec.decode (HZ *ᵥ F2.indicator Φ) ∉ C.C_X, w Φ) =
        ∑ Φ with (C.xDistProblem HZ).L *ᵥ
            (F2.indicator Φ + dec.decode ((C.xDistProblem HZ).H *ᵥ F2.indicator Φ)) ≠ 0, w Φ := by
    refine sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp only [mem_filter, mem_univ, true_and, xDistProblem_H, ne_eq,
      xDistProblem_L_mulVec_eq_zero_iff]
  rw [hsum_eq]
  exact hdec.prob_logicalFail_le_of_ldpc hrow hcol hrc
    ((C.distGE_xDistProblem_iff hZ d).2 hd) hd1 h hr

/-- **CSS LDPC `Z`-error decoding threshold**: dual counterpart of `prob_xLogicalFail_le_of_ldpc`
for `Z`-errors corrected using an `X`-check matrix `HX` generating `C.C_X`. -/
theorem prob_zLogicalFail_le_of_ldpc [DecidableEq ι] {ρX : Type*} [Fintype ρX] (C : CSSCode ι)
    [DecidablePred (· ∈ C.C_Z)] {HX : Matrix ρX ι F2} (hX : LinearCode.ofGenerator HX = C.C_X)
    {dec : Decoder (C.zDistProblem HX)} (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HX.row k) ≤ r) (hcol : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : C.ZDistGE d) (hd1 : 1 ≤ d) {w : Finset ι → ℝ} {p : ℝ}
    (h : IsLocalStochastic w (fun _ => p))
    (hr : 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p < 1) :
    ∑ Φ with F2.indicator Φ + dec.decode (HX *ᵥ F2.indicator Φ) ∉ C.C_Z, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ)) *
        (2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * Real.sqrt p) := by
  let _ : DecidablePred (· ∈ C.dual.C_X) := inferInstanceAs (DecidablePred (· ∈ C.C_Z))
  exact C.dual.prob_xLogicalFail_le_of_ldpc hX hdec hrow hcol hrc hd hd1 h hr

/-- **CSS LDPC `X`-error decoding threshold with heralded erasures**: for a CSS code `C` with
`Z`-check matrix `HZ` generating `C.C_Z`, `X`-distance at least `d ≥ 1`, row weights at most `r`,
and column weights at most `c` (`1 ≤ (r - 1) * c`), any erasure-cluster-halving decoder fails
logically on a compatible error realization under joint local stochastic erasure–Pauli noise with
`e * (r - 1) * c * (pE + 2 * √pP) < 1` with probability at most the Peierls bound. -/
theorem prob_xErasureLogicalFail_le_of_ldpc [DecidableEq ι] {ρZ : Type*} [Fintype ρZ]
    (C : CSSCode ι) [DecidablePred (· ∈ C.C_X)] {HZ : Matrix ρZ ι F2}
    (hZ : LinearCode.ofGenerator HZ = C.C_Z) {dec : ErasureDecoder (C.xDistProblem HZ)}
    (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HZ.row k) ≤ r) (hcol : ∀ i, hammingNorm (HZ.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : C.XDistGE d) (hd1 : 1 ≤ d)
    {w : Finset (Bool × ι) → ℝ} {pE pP : ℝ}
    (h : IsLocalStochastic w (erasurePauliRate pE pP))
    (hr : Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * (pE + 2 * Real.sqrt pP) < 1) :
    ∑ Φ with ∃ f : ι → F2,
        F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
        f + dec.decode (erasureSet Φ) (HZ *ᵥ f) ∉ C.C_X, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ)) *
        (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * (pE + 2 * Real.sqrt pP)) ^ d /
        (1 - Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * (pE + 2 * Real.sqrt pP)) := by
  have hsum_eq :
      (∑ Φ with ∃ f : ι → F2,
          F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
          f + dec.decode (erasureSet Φ) (HZ *ᵥ f) ∉ C.C_X, w Φ) =
        ∑ Φ with ∃ f : ι → F2,
          F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
          (C.xDistProblem HZ).L *ᵥ
            (f + dec.decode (erasureSet Φ) ((C.xDistProblem HZ).H *ᵥ f)) ≠ 0, w Φ := by
    refine sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp only [mem_filter, mem_univ, true_and, xDistProblem_H, ne_eq,
      xDistProblem_L_mulVec_eq_zero_iff]
  rw [hsum_eq]
  exact hdec.prob_logicalFail_le_of_ldpc hrow hcol hrc
    ((C.distGE_xDistProblem_iff hZ d).2 hd) hd1 h hr

/-- **CSS LDPC `Z`-error decoding threshold with heralded erasures**: dual counterpart of
`prob_xErasureLogicalFail_le_of_ldpc`. -/
theorem prob_zErasureLogicalFail_le_of_ldpc [DecidableEq ι] {ρX : Type*} [Fintype ρX]
    (C : CSSCode ι) [DecidablePred (· ∈ C.C_Z)] {HX : Matrix ρX ι F2}
    (hX : LinearCode.ofGenerator HX = C.C_X) {dec : ErasureDecoder (C.zDistProblem HX)}
    (hdec : dec.IsClusterHalving) {r c d : ℕ}
    (hrow : ∀ k, hammingNorm (HX.row k) ≤ r) (hcol : ∀ i, hammingNorm (HX.col i) ≤ c)
    (hrc : 1 ≤ (r - 1) * c) (hd : C.ZDistGE d) (hd1 : 1 ≤ d)
    {w : Finset (Bool × ι) → ℝ} {pE pP : ℝ}
    (h : IsLocalStochastic w (erasurePauliRate pE pP))
    (hr : Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * (pE + 2 * Real.sqrt pP) < 1) :
    ∑ Φ with ∃ f : ι → F2,
        F2.support f \ erasureSet Φ ⊆ pauliSet Φ ∧
        f + dec.decode (erasureSet Φ) (HX *ᵥ f) ∉ C.C_Z, w Φ ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ)) *
        (Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * (pE + 2 * Real.sqrt pP)) ^ d /
        (1 - Real.exp 1 * (((r - 1) * c : ℕ) : ℝ) * (pE + 2 * Real.sqrt pP)) := by
  let _ : DecidablePred (· ∈ C.dual.C_X) := inferInstanceAs (DecidablePred (· ∈ C.C_Z))
  exact C.dual.prob_xErasureLogicalFail_le_of_ldpc hX hdec hrow hcol hrc hd hd1 h hr

end CSSCode
