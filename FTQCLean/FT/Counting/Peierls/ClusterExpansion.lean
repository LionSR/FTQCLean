/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Percolation.LabelComponents
import FTQCLean.FT.Noise.Models.ForcedFaults
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# Rooted and unrooted cluster sums

To estimate a sum over cluster covers of a fixed set of roots, give each vertex an
independent chance of being open. If a cover is open and its external boundary is closed,
it is exactly the union of open components meeting the roots. These events are disjoint.
`SimpleGraph.sum_pow_card_clusterCover_le` thus bounds the whole generating function,
including the empty root set, without a geometric-series prefactor.

The auxiliary percolation is only a counting device. The applications to syndrome measurement
do not assume independent or even positive fault-path weights.
-/

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {S K R : Finset V}

/-- A union of whole components of the subgraph on `S`. -/
def IsComponentUnion (G : SimpleGraph V) (S K : Finset V) : Prop :=
  K ⊆ S ∧ ∀ ⦃x y⦄, x ∈ K → y ∈ S → G.Adj x y → y ∈ K

theorem IsComponentUnion.componentOf_subset (h : G.IsComponentUnion S K) {x : V} (hx : x ∈ K) :
    G.componentOf S x ⊆ K := by
  intro y hy
  obtain ⟨hxS, hyS, ⟨w⟩⟩ := mem_componentOf.1 hy
  suffices ∀ {u v : (S : Set V)}, (G.induce (S : Set V)).Walk u v → u.val ∈ K → v.val ∈ K from
    this w hx
  intro u v p
  induction p with
  | nil => exact id
  | @cons a b c hab _ ih => exact fun ha => ih (h.2 ha b.property hab)

theorem isComponentUnion_componentOf (G : SimpleGraph V) (S : Finset V) (x : V) :
    G.IsComponentUnion S (G.componentOf S x) :=
  ⟨G.componentOf_subset S x, fun _ _ hx hy hxy => mem_componentOf_of_adj hx hy hxy⟩

variable [DecidableEq V]

theorem isComponentUnion_reachSet (G : SimpleGraph V) (S R : Finset V) :
    G.IsComponentUnion S (G.reachSet S R) := by
  refine ⟨G.reachSet_subset S R, fun x y hx hy hxy => ?_⟩
  exact componentOf_subset_reachSet hx (mem_componentOf_of_adj (self_mem_componentOf
    (G.reachSet_subset S R hx)) hy hxy)

theorem isClusterCover_reachSet (G : SimpleGraph V) (h : R ⊆ S) :
    G.IsClusterCover R (G.reachSet S R) := by
  refine ⟨fun x hx => mem_reachSet.2 ⟨h hx, x, mem_inter.2 ⟨self_mem_componentOf (h hx), hx⟩⟩,
    fun v hv => ?_⟩
  obtain ⟨hvS, u, hu⟩ := mem_reachSet.1 hv
  obtain ⟨huv, huR⟩ := mem_inter.1 hu
  have hp := (isConnectedFinset_componentOf (G := G) hvS).preconnected
    ⟨u, huv⟩ ⟨v, self_mem_componentOf hvS⟩
  exact ⟨u, huR, hp.induce_mono (B := (G.reachSet S R : Set V))
    (fun _ hx => componentOf_subset_reachSet hv hx)⟩

theorem IsComponentUnion.reachSet_eq (h : G.IsComponentUnion S K) (hK : G.IsClusterCover R K) :
    G.reachSet S R = K := by
  refine Subset.antisymm (fun v hv => ?_) (fun v hv => ?_)
  · obtain ⟨_, u, hu⟩ := mem_reachSet.1 hv
    obtain ⟨huv, huR⟩ := mem_inter.1 hu
    obtain ⟨hvS, huS, hp⟩ := mem_componentOf.1 huv
    exact h.componentOf_subset (hK.subset huR) (mem_componentOf.2 ⟨huS, hvS, hp.symm⟩)
  · obtain ⟨u, hu, hp⟩ := hK.2 v hv
    refine mem_reachSet.2 ⟨h.1 hv, u, mem_inter.2 ⟨?_, hu⟩⟩
    exact mem_componentOf.2 ⟨h.1 hv, h.1 (hK.subset hu),
      hp.symm.induce_mono (B := (S : Set V)) (fun _ hx => h.1 hx)⟩

/-- The distinct nonempty connected components inside `S`. -/
noncomputable def componentsIn (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  S.image (G.componentOf S)

theorem mem_componentsIn : K ∈ G.componentsIn S ↔
    G.IsConnectedFinset K ∧ G.IsComponentUnion S K := by
  constructor
  · intro hk
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hk
    exact ⟨isConnectedFinset_componentOf hx, G.isComponentUnion_componentOf S x⟩
  · rintro ⟨hc, hu⟩
    obtain ⟨x, hx⟩ := hc.nonempty
    exact mem_image.2 ⟨x, hu.1 hx, Subset.antisymm (hu.componentOf_subset hx)
      (subset_componentOf_of_isConnectedFinset hu.1 hc hx)⟩

theorem pairwiseDisjoint_componentsIn (G : SimpleGraph V) (S : Finset V) :
    (G.componentsIn S : Set (Finset V)).PairwiseDisjoint id := by
  intro A hA B hB hne
  obtain ⟨u, _, rfl⟩ := mem_image.1 hA
  obtain ⟨v, _, rfl⟩ := mem_image.1 hB
  exact disjoint_componentOf_of_ne hne

theorem biUnion_componentsIn (G : SimpleGraph V) (S : Finset V) :
    (G.componentsIn S).biUnion id = S := by
  ext x
  constructor
  · intro hx
    obtain ⟨K, hK, hxK⟩ := mem_biUnion.1 hx
    exact (mem_componentsIn.1 hK).2.1 hxK
  · exact fun hx => mem_biUnion.2 ⟨_, mem_image_of_mem _ hx, self_mem_componentOf hx⟩

variable [Fintype V] [DecidableRel G.Adj]

/-- The external vertex boundary. -/
def outerBoundary (G : SimpleGraph V) [DecidableRel G.Adj] (K : Finset V) : Finset V :=
  (K.biUnion (fun v => G.neighborFinset v)) \ K

theorem mem_outerBoundary {v : V} : v ∈ G.outerBoundary K ↔
    (∃ x ∈ K, G.Adj x v) ∧ v ∉ K := by
  simp [outerBoundary]

theorem isComponentUnion_iff : G.IsComponentUnion S K ↔ K ⊆ S ∧ Disjoint (G.outerBoundary K) S := by
  rw [Finset.disjoint_left]
  constructor
  · refine fun h => ⟨h.1, fun v hv hvS => ?_⟩
    obtain ⟨⟨x, hx, ha⟩, hn⟩ := mem_outerBoundary.1 hv
    exact hn (h.2 hx hvS ha)
  · rintro ⟨hKS, hd⟩
    refine ⟨hKS, fun x y hx hy ha => ?_⟩
    by_contra hn
    exact hd (mem_outerBoundary.2 ⟨⟨x, hx, ha⟩, hn⟩) hy

theorem card_outerBoundary_le {Δ : ℕ} (hΔ : ∀ v, #(G.neighborFinset v) ≤ Δ) (K : Finset V) :
    #(G.outerBoundary K) ≤ Δ * #K := by
  calc
    _ ≤ #(K.biUnion (fun v => G.neighborFinset v)) := card_le_card sdiff_subset
    _ ≤ ∑ v ∈ K, #(G.neighborFinset v) := card_biUnion_le
    _ ≤ ∑ _v ∈ K, Δ := sum_le_sum fun v _ => hΔ v
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

open Classical in
/-- A generating function with arbitrary vertex probabilities. Each cluster cover
may be charged up to its probability of being open with a closed external boundary. -/
theorem sum_clusterCover_weight_le {p : V → ℝ} {x : Finset V → ℝ}
    (hp : ∀ v, 0 ≤ p v) (hp' : ∀ v, p v ≤ 1)
    (hb : ∀ K, x K ≤ (∏ v ∈ K, p v) * ∏ v ∈ G.outerBoundary K, (1 - p v))
    (R : Finset V) :
    ∑ K with G.IsClusterCover R K, x K ≤ ∏ v ∈ R, p v := by
  let w := faultWeight p
  have hw : ∀ S, 0 ≤ w S := faultWeight_nonneg hp hp'
  calc
    _ ≤ ∑ K with G.IsClusterCover R K, ∑ S with R ⊆ S ∧ G.reachSet S R = K, w S := by
      refine sum_le_sum fun K hk => ?_
      have hK := (mem_filter.1 hk).2
      have hd : Disjoint K (G.outerBoundary K) := disjoint_sdiff
      refine (hb K).trans ?_
      rw [← sum_faultWeight_forced _ hd]
      refine sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) fun S _ _ => hw S
      have hu := isComponentUnion_iff.2 (mem_filter.1 hS).2
      exact mem_filter.2 ⟨mem_univ _, hK.subset.trans hu.1, hu.reachSet_eq hK⟩
    _ = ∑ S with R ⊆ S, w S := by
      simp_rw [← filter_filter]
      refine sum_fiberwise_of_maps_to (g := fun S => G.reachSet S R) ?_ _
      exact fun S hS => mem_filter.2 ⟨mem_univ _, G.isClusterCover_reachSet (mem_filter.1 hS).2⟩
    _ = _ := sum_faultWeight_superset _ _

open Classical in
/-- Sum over any collection of connected clusters, charging only vertices which
can serve as roots. -/
theorem sum_connected_weight_le {p : V → ℝ} {x : Finset V → ℝ}
    (hp : ∀ v, 0 ≤ p v) (hp' : ∀ v, p v ≤ 1) (hx : ∀ K, 0 ≤ x K)
    (hb : ∀ K, x K ≤ (∏ v ∈ K, p v) * ∏ v ∈ G.outerBoundary K, (1 - p v))
    {A : Finset (Finset V)} {S : Finset V}
    (hA : ∀ K ∈ A, G.IsConnectedFinset K ∧ ∃ v ∈ S, v ∈ K) :
    ∑ K ∈ A, x K ≤ ∑ v ∈ S, p v := by
  have hsub : A ⊆ S.biUnion (fun v => univ.filter (G.IsClusterCover {v})) := by
    intro K hK
    obtain ⟨hc, v, hv, hv'⟩ := hA K hK
    exact mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨mem_univ _,
      hc.isClusterCover (singleton_nonempty v) (singleton_subset_iff.2 hv')⟩⟩
  calc
    _ ≤ ∑ K ∈ S.biUnion (fun v => univ.filter (G.IsClusterCover {v})), x K :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hx _
    _ ≤ ∑ v ∈ S, ∑ K with G.IsClusterCover {v} K, x K :=
      sum_biUnion_le_sum_of_nonneg _ _ _ hx
    _ ≤ _ := sum_le_sum fun v _ => by simpa using sum_clusterCover_weight_le hp hp' hb {v}

private theorem uniform_charge_le {Δ : ℕ} (hΔ : ∀ v, #(G.neighborFinset v) ≤ Δ)
    {p x : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ x) (hb : x ≤ p * (1 - p) ^ Δ)
    (K : Finset V) :
    x ^ #K ≤ (∏ _v ∈ K, p) * ∏ _v ∈ G.outerBoundary K, (1 - p) := by
  rw [prod_const, prod_const]
  refine (pow_le_pow_left₀ hx hb #K).trans ?_
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sub_nonneg.mpr hp')
    (sub_le_self _ hp) (card_outerBoundary_le hΔ K)) (pow_nonneg hp _)

omit [DecidableEq V] in
open Classical in
/-- **A multiroot generating function bound.** If `x ≤ p(1-p)^Δ`, summing `x^|K|`
over all cluster covers of `R` costs at most `p^|R|`. -/
theorem sum_pow_card_clusterCover_le {Δ : ℕ} (hΔ : ∀ v, #(G.neighborFinset v) ≤ Δ)
    {p x : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ x) (hb : x ≤ p * (1 - p) ^ Δ)
    (R : Finset V) :
    ∑ K with G.IsClusterCover R K, x ^ #K ≤ p ^ #R := by
  simpa only [prod_const] using sum_clusterCover_weight_le (fun _ => hp) (fun _ => hp')
    (uniform_charge_le hΔ hp hp' hx hb) R

omit [DecidableEq V] in
open Classical in
/-- The unrooted sum is bounded by summing once for each possible root. -/
theorem sum_pow_card_connected_le {Δ : ℕ} (hΔ : ∀ v, #(G.neighborFinset v) ≤ Δ)
    {p x : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ x) (hb : x ≤ p * (1 - p) ^ Δ) :
    ∑ K with G.IsConnectedFinset K, x ^ #K ≤ Fintype.card V * p := by
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_connected_weight_le (fun _ => hp) (fun _ => hp') (fun K => pow_nonneg hx _)
    (uniform_charge_le hΔ hp hp' hx hb) ?_
  intro K hK
  have hc := (mem_filter.1 hK).2
  obtain ⟨v, hv⟩ := hc.nonempty
  exact ⟨hc, v, mem_univ _, hv⟩

end SimpleGraph

/-- For complex weights, a product bound on all nonempty intersections implies a
bound on a union. Inclusion-exclusion is done before taking absolute values. -/
theorem Finset.norm_sum_biUnion_le_exp {I Ω : Type*} [DecidableEq Ω]
    (s : Finset I) (A : I → Finset Ω) (w : Ω → ℂ) (b : I → ℝ)
    (hb : ∀ i ∈ s, 0 ≤ b i)
    (h : ∀ t ⊆ s, ∀ ht : t.Nonempty,
      ‖∑ ω ∈ t.inf' ht A, w ω‖ ≤ ∏ i ∈ t, b i) :
    ‖∑ ω ∈ s.biUnion A, w ω‖ ≤ Real.exp (∑ i ∈ s, b i) - 1 := by
  classical
  rw [inclusion_exclusion_sum_biUnion]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ t : s.powerset.filter (·.Nonempty), ∏ i ∈ t.val, b i := by
      refine sum_le_sum fun t _ => ?_
      obtain ⟨h₁, h₂⟩ := mem_filter.1 t.property
      rw [norm_zsmul (𝕜 := ℂ)]
      simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one,
        one_pow, one_mul]
      exact h t (mem_powerset.1 h₁) h₂
    _ = (∏ i ∈ s, (1 + b i)) - 1 := by
      rw [prod_one_add, univ_eq_attach,
        sum_attach (s.powerset.filter (·.Nonempty)) (fun t => ∏ i ∈ t, b i)]
      have he : s.powerset.filter (·.Nonempty) = s.powerset.erase ∅ := by
        ext t
        simp only [mem_filter, mem_erase, ne_empty_iff_nonempty, and_comm]
      rw [he, sum_erase_eq_sub (mem_powerset.2 (empty_subset s)), prod_empty]
    _ ≤ _ := by
      rw [Real.exp_sum]
      refine sub_le_sub ?_ le_rfl
      exact prod_le_prod₀
        (fun i hi => add_nonneg zero_le_one (hb i hi)) fun _ _ => by
          rw [add_comm]; exact Real.add_one_le_exp _
