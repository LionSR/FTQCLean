/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceComputation
import FTQCLean.FT.ThresholdTheorem

/-!
# Gadgets that share their decoding

In transversal algorithmic fault tolerance (Zhou et al., arXiv:2406.17653v2) a logical gate is
followed by a constant number of rounds of syndrome extraction, fewer than the distance. A single
gate with its rounds is then not a fault-tolerant gadget by itself: its syndrome is decoded
together with the syndromes of the gates before and after it. This file gives such a gadget its
own bad family, so that the whole circuit is fault tolerant in the composable sense of
He, Nguyen and Pattison (arXiv:2508.08246v2, Proposition 5.1), `ComposableFT.FaultTolerant`, and
the failure probability is a sum over the gadgets.

Let `G` be a graph on the fault locations. The bad family of the gadget at the region `A` is
`BadFamily.halfBadAt G d A`: the halves of the connected clusters of `G` that have at least `d`
locations and meet `A`.

* The cluster may leave `A`. The number of connected clusters of size `s` through a given location
  of a graph of degree `Δ` is at most `(e Δ)^(s-1)`, so the weight enumerator is at most
  `clusterBound |A| Δ d p`: proportional to the size of the gadget, not of the circuit.
* If the gadgets cover the circuit, a fault set that avoids all their bad families contains no
  half-faulty connected cluster of size `≥ d` at all.
* The graph `G` need not be the graph of one decoding problem. A circuit with intermediate
  measurements and feed-forward is decoded many times, once per stage and per sequence of earlier
  outcomes. If the graphs of all these problems lie in `G`, one fault set without a half-faulty
  cluster of `G` is decoded correctly by all of them. The bad family does not depend on the
  outcomes, which is what `ComposableFT.FaultTolerant` requires.

## Main definitions

* `BadFamily.halfBadAt`: the bad family of the gadget at a region.

## Main statements

* `BadFamily.enumerator_halfBadAt_le`: its weight enumerator is at most `clusterBound |A| Δ d p`.
* `BadFamily.avoiding_biUnion_halfBadAt_iff`: gadgets that cover the circuit see every cluster.
* `Decoder.IsClusterHalving.mulVec_eq_zero_of_avoiding`: a fault set without a half-faulty cluster
  of a graph containing the decoding graph is decoded correctly.
* `ComposableFT.FaultTolerant.of_sharedClusters`,
  `ComposableFT.FaultTolerant.tv_le_of_sharedClusters`: a protocol that is ideal when all its
  decoding problems succeed is fault tolerant for the union of the bad families of its gadgets, and
  its error is at most the sum of the cluster bounds of the gadgets.
* `SurfaceComputation.Witnessed.ofClusterAt`: the failure of one such gadget is a witnessed event,
  as used by `SurfaceComputation.Computation`.
* `ComposableFT.decodedOutLaw_faultTolerant_gadgets`: the gadgets of a stabilizer circuit with a
  decoded readout.

## References

* H. Zhou et al., arXiv:2406.17653v2, Supplementary Information, Theorem 10.
* Z. He, Q. T. Nguyen, C. A. Pattison, *Composable quantum fault-tolerance*, arXiv:2508.08246v2,
  Propositions 4.9, 5.1, 5.2.
-/

open Finset

/-- A finite set that is connected in a graph is connected in every larger graph. -/
theorem SimpleGraph.IsConnectedFinset.mono {V : Type*} {G G' : SimpleGraph V} {C : Finset V}
    (h : G ≤ G') (hC : G.IsConnectedFinset C) : G'.IsConnectedFinset C :=
  SimpleGraph.Connected.mono (fun _ _ hab => h hab) hC

/-- If every nonzero entry of the check matrix of `P` is a nonzero entry of that of `Q`, the
decoding graph of `P` is contained in that of `Q`. -/
theorem DistProblem.adjGraph_le_of_support {Con Obs Obs' ι : Type*} [Fintype Con] [Fintype Obs]
    [Fintype Obs'] [Fintype ι] {P : DistProblem Con Obs ι} {Q : DistProblem Con Obs' ι}
    (h : ∀ c i, P.H c i ≠ 0 → Q.H c i ≠ 0) : P.adjGraph ≤ Q.adjGraph :=
  fun _ _ ⟨hne, c, hi, hj⟩ => ⟨hne, c, h c _ hi, h c _ hj⟩

namespace BadFamily

section HalfBadAt

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidablePred G.IsConnectedFinset]

/-- **The bad family of the gadget at the region `A`**: the halves of the connected clusters of
`G` that have at least `d` locations and meet `A`. The cluster may leave `A`, since neighbouring
gadgets are decoded together. -/
def halfBadAt (d : ℕ) (A : Finset V) : BadFamily V :=
  halfBad ((G.connectedClustersGE d).filter fun C => ¬ Disjoint C A)

variable {G} {d : ℕ}

/-- A fault set hits the bad family of the gadget at `A` exactly if some connected cluster of size
at least `d` that meets `A` is at least half faulty. -/
theorem not_avoiding_halfBadAt_iff {A E : Finset V} :
    ¬ (halfBadAt G d A).Avoiding E ↔ ∃ C : Finset V, d ≤ C.card ∧ G.IsConnectedFinset C ∧
      ¬ Disjoint C A ∧ C.card ≤ 2 * (C ∩ E).card := by
  rw [halfBadAt, not_avoiding_halfBad_iff]
  simp only [mem_filter, SimpleGraph.mem_connectedClustersGE, and_assoc]

/-- **Gadgets that cover the circuit see every cluster.** A fault set avoids the bad families of
all gadgets if and only if it has no half-faulty connected cluster of size at least `d`. -/
theorem avoiding_biUnion_halfBadAt_iff {κ : Type*} [Fintype κ] {A : κ → Finset V}
    (hA : ∀ v, ∃ g, v ∈ A g) (E : Finset V) :
    BadFamily.Avoiding (univ.biUnion fun g => halfBadAt G d (A g)) E ↔
      (halfBad (G.connectedClustersGE d)).Avoiding E := by
  constructor
  · intro h
    by_contra hE
    obtain ⟨C, hC, hhalf⟩ := (not_avoiding_halfBad_iff _ _).1 hE
    obtain ⟨hdC, hconn⟩ := SimpleGraph.mem_connectedClustersGE.1 hC
    obtain ⟨v, hv⟩ := hconn.nonempty
    obtain ⟨g, hg⟩ := hA v
    refine not_avoiding_halfBadAt_iff.2
      ⟨C, hdC, hconn, Finset.not_disjoint_iff.2 ⟨v, hv, hg⟩, hhalf⟩ fun f hf => ?_
    exact h f (mem_biUnion.2 ⟨g, mem_univ g, hf⟩)
  · intro h f hf hfE
    obtain ⟨g, -, hf⟩ := mem_biUnion.1 hf
    obtain ⟨C, hdC, hconn, -, hhalf⟩ := not_avoiding_halfBadAt_iff.1 fun h' => h' f hf hfE
    exact (not_avoiding_halfBad_iff _ _).2
      ⟨C, SimpleGraph.mem_connectedClustersGE.2 ⟨hdC, hconn⟩, hhalf⟩ h

omit [DecidablePred G.IsConnectedFinset] in
/-- The connected clusters of size `s` that meet `A` number at most `|A| / (e Δ) · (e Δ)^s`. -/
theorem card_clusters_meeting_le [DecidableRel G.Adj] [DecidablePred G.IsConnectedFinset] {Δ : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd : 1 ≤ d) (A : Finset V) {s : ℕ}
    (hs : d ≤ s) :
    (#(((G.connectedClustersGE d).filter fun C => ¬ Disjoint C A).filter fun C => C.card = s) : ℝ)
      ≤ (#A : ℝ) / (Real.exp 1 * Δ) * (Real.exp 1 * Δ) ^ s := by
  have hsub : (((G.connectedClustersGE d).filter fun C => ¬ Disjoint C A).filter
      fun C => C.card = s) ⊆
        A.biUnion fun v => {C : Finset V | C.card = s ∧ v ∈ C ∧ G.IsConnectedFinset C} := by
    intro C hC
    simp only [mem_filter, SimpleGraph.mem_connectedClustersGE] at hC
    obtain ⟨⟨⟨-, hconn⟩, hdis⟩, hcard⟩ := hC
    obtain ⟨v, hvC, hvA⟩ := Finset.not_disjoint_iff.1 hdis
    exact mem_biUnion.2 ⟨v, hvA, mem_filter.2 ⟨mem_univ _, hcard, hvC, hconn⟩⟩
  have hlam : 0 < Real.exp 1 * (Δ : ℝ) := by
    have : (0 : ℝ) < Δ := Nat.cast_pos.2 (by omega)
    positivity
  have hpow : (#A : ℝ) / (Real.exp 1 * Δ) * (Real.exp 1 * Δ) ^ s =
      (#A : ℝ) * (Real.exp 1 * Δ) ^ (s - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (hd.trans hs), pow_succ']
    field_simp
  calc (#(((G.connectedClustersGE d).filter fun C => ¬ Disjoint C A).filter
        fun C => C.card = s) : ℝ)
      ≤ ∑ v ∈ A, (#{C : Finset V | C.card = s ∧ v ∈ C ∧ G.IsConnectedFinset C} : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _v ∈ A, (Real.exp 1 * (Δ : ℝ)) ^ (s - 1) :=
        sum_le_sum fun v _ => G.card_connectedFinset_mem_le hΔ v s
    _ = (#A : ℝ) / (Real.exp 1 * Δ) * (Real.exp 1 * Δ) ^ s := by
        rw [hpow, sum_const, nsmul_eq_mul]

/-- **The weight enumerator of one gadget** is at most `clusterBound |A| Δ d p`, the bound of the
library for a gadget with `|A|` locations that is decoded alone (Zhou et al., arXiv:2406.17653v2,
SI Theorem 10, counting the clusters from the locations of the gadget). -/
theorem enumerator_halfBadAt_le [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd : 1 ≤ d) (A : Finset V) {p : ℝ}
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    (halfBadAt G d A).enumerator (fun _ => p) ≤ SurfaceComputation.clusterBound #A Δ d p := by
  have hΔ' : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ1
  have hexp : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hp1 : p ≤ 1 := by
    have h1 : 1 ≤ Real.exp 1 * Δ := one_le_mul_of_one_le_of_one_le hexp hΔ'
    have h2 : 2 * Real.sqrt p ≤ 2 * Real.exp 1 * Δ * Real.sqrt p := by
      have := Real.sqrt_nonneg p
      nlinarith
    have := Real.sq_sqrt hp
    nlinarith [Real.sqrt_nonneg p]
  have e : 2 * (Real.exp 1 * Δ) * Real.sqrt p = 2 * Real.exp 1 * Δ * Real.sqrt p := by ring
  have h := enumerator_halfBad_le (A := (#A : ℝ) / (Real.exp 1 * Δ)) (lam := Real.exp 1 * Δ)
    ((G.connectedClustersGE d).filter fun C => ¬ Disjoint C A) hp hp1 (by positivity)
    (by positivity) (e ▸ hr) (fun s hs => card_clusters_meeting_le hΔ hΔ1 hd A hs)
    fun C hC => (SimpleGraph.mem_connectedClustersGE.1 (mem_filter.1 hC).1).1
  rw [e] at h
  exact h

/-- The weight enumerator of all gadgets together is at most the sum of their cluster bounds. -/
theorem enumerator_biUnion_halfBadAt_le {κ : Type*} [Fintype κ] [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd : 1 ≤ d) (A : κ → Finset V)
    {p : ℝ} (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    BadFamily.enumerator (univ.biUnion fun g => halfBadAt G d (A g)) (fun _ => p) ≤
      ∑ g, SurfaceComputation.clusterBound #(A g) Δ d p :=
  (enumerator_biUnion_le univ _ fun _ => hp).trans
    (sum_le_sum fun g _ => enumerator_halfBadAt_le hΔ hΔ1 hd (A g) hp hr)

end HalfBadAt

end BadFamily

/-- **A fault set without a half-faulty cluster is decoded correctly**, also when the clusters are
those of a graph `G` larger than the decoding graph of the problem. -/
theorem Decoder.IsClusterHalving.mulVec_eq_zero_of_avoiding {Con Obs ι : Type*} [Fintype Con]
    [Fintype Obs] [Fintype ι] [DecidableEq ι] {P : DistProblem Con Obs ι} {dec : Decoder P}
    (hdec : dec.IsClusterHalving) {d : ℕ} (hd : P.DistGE d) {G : SimpleGraph ι}
    [DecidablePred G.IsConnectedFinset] (hG : P.adjGraph ≤ G) {E : Finset ι}
    (hE : (BadFamily.halfBad (G.connectedClustersGE d)).Avoiding E) :
    P.L.mulVec (F2.indicator E + dec.decode (P.H.mulVec (F2.indicator E))) = 0 := by
  by_contra hfail
  obtain ⟨C, hdC, hconn, hhalf⟩ := hdec.exists_halfFaulty_cluster_of_fail hd hfail
  rw [F2.support_indicator] at hhalf
  exact (BadFamily.not_avoiding_halfBad_iff _ _).2
    ⟨C, SimpleGraph.mem_connectedClustersGE.2 ⟨hdC, hconn.mono hG⟩, hhalf⟩ hE

namespace ComposableFT

namespace FaultTolerant

variable {ι κ J Out : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {Con Obs : J → Type*} [∀ j, Fintype (Con j)] [∀ j, Fintype (Obs j)]

/-- **Gadgets that share their decoding are fault tolerant together.** Let a protocol be decoded by
the decoders `dec j` of the problems `P j` (one per stage and per sequence of earlier outcomes) on
one set of fault locations, each of distance `d` and cluster-halving (for instance of minimum
weight), and let the decoding graphs all lie in one graph `G`. If the protocol has the ideal law
whenever no decoder fails, it is fault tolerant in the sense of He, Nguyen and Pattison
(arXiv:2508.08246v2, Proposition 5.1) for the union of the bad families of any gadgets `A g` that
cover the locations. -/
theorem of_sharedClusters (P : ∀ j, DistProblem (Con j) (Obs j) ι) (dec : ∀ j, Decoder (P j))
    (hdec : ∀ j, (dec j).IsClusterHalving) {d : ℕ} (hd : ∀ j, (P j).DistGE d)
    {G : SimpleGraph ι} [DecidablePred G.IsConnectedFinset] (hG : ∀ j, (P j).adjGraph ≤ G)
    {A : κ → Finset ι} (hA : ∀ i, ∃ g, i ∈ A g) {runWith : Finset ι → OptionOutLaw Out}
    {ideal : Out → ℝ}
    (hrun : ∀ E, (∀ j, (P j).L.mulVec (F2.indicator E +
      (dec j).decode ((P j).H.mulVec (F2.indicator E))) = 0) → runWith E = liftIdeal ideal) :
    FaultTolerant runWith ideal (univ.biUnion fun g => BadFamily.halfBadAt G d (A g)) :=
  ⟨fun E hE => hrun E fun j => (hdec j).mulVec_eq_zero_of_avoiding (hd j) (hG j)
    ((BadFamily.avoiding_biUnion_halfBadAt_iff hA E).1 hE)⟩

/-- **The error of gadgets that share their decoding is the sum of the bounds of the gadgets.**
For a protocol that is fault tolerant for the bad families of the gadgets `A g`, under local
stochastic noise of rate `p < (2 e Δ)⁻²`, the output law is within `∑ g, clusterBound |A g| Δ d p`
of the ideal law in total variation (He, Nguyen, Pattison, arXiv:2508.08246v2, Proposition 5.2,
with the enumerators of the gadgets). -/
theorem tv_le_of_sharedClusters [Fintype Out] {G : SimpleGraph ι} [DecidableRel G.Adj]
    [DecidablePred G.IsConnectedFinset] {Δ d : ℕ} (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ)
    (hΔ1 : 1 ≤ Δ) (hd : 1 ≤ d) {A : κ → Finset ι} {runWith : Finset ι → OptionOutLaw Out}
    {ideal : Out → ℝ}
    (h : FaultTolerant runWith ideal (univ.biUnion fun g => BadFamily.halfBadAt G d (A g)))
    (hrun : ∀ E, IsProbDist (runWith E)) (hideal : IsProbDist ideal) {w : Finset ι → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    tvDist (mixedLaw w runWith) (liftIdeal ideal) ≤
      ∑ g, SurfaceComputation.clusterBound #(A g) Δ d p :=
  (h.tv_le hrun hideal hw).trans (BadFamily.enumerator_biUnion_halfBadAt_le hΔ hΔ1 hd A hp hr)

end FaultTolerant

open FTQCLean.Semantics in
/-- **The gadgets of a stabilizer circuit with a decoded readout.** For a circuit whose detectors
and observables have the deterministic values `(d₀, o₀)` without faults, the output law decoded by
a cluster-halving decoder is fault tolerant for the bad families of any gadgets `A g` that cover
the fault mechanisms, the clusters being those of the decoding graph of the whole circuit
(`ComposableFT.decodedOutLaw_faultTolerant` has one bad family for the whole circuit). -/
theorem decodedOutLaw_faultTolerant_gadgets {Q D O κ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O] [Fintype κ]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c)
    {dec : Decoder (dem c δ Λ)} (hdec : dec.IsClusterHalving)
    {d : ℕ} (hd : (dem c δ Λ).DistGE d)
    [DecidablePred (dem c δ Λ).adjGraph.IsConnectedFinset] {A : κ → Finset Λ.Mech}
    (hA : ∀ i, ∃ g, i ∈ A g) (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0) :
    FaultTolerant (fun E => decodedOutLaw c δ Λ dec d₀ ρ (F2.indicator E)) (delta o₀)
      (univ.biUnion fun g => BadFamily.halfBadAt (dem c δ Λ).adjGraph d (A g)) :=
  (decodedOutLaw_faultTolerant c δ Λ hdec hd ρ d₀ o₀ hdet).mono fun E hE =>
    (BadFamily.avoiding_biUnion_halfBadAt_iff hA E).1 hE

end ComposableFT

namespace SurfaceComputation

/-- **The failure of a gadget that is decoded together with others is a witnessed event.** The
gadget occupies the region `A` of a block of locations `emb : S ↪ Loc` that carries a graph of
degree at most `Δ`. If every failing run has a half-faulty connected cluster of size at least `d`
that meets `A`, the failure has weight `clusterBound |A| Δ d p`. The witnesses lie in the whole
block, so the failures of two gadgets of one block may share a witness; those of gadgets in
different blocks do not (`Witnessed.and`). -/
theorem Witnessed.ofClusterAt {Loc Ω S : Type*} [Fintype S] [DecidableEq S]
    {path : Ω → Finset Loc} (emb : S ↪ Loc) (G : SimpleGraph S) [DecidableRel G.Adj] {Δ d : ℕ}
    (hΔ : ∀ v, (G.neighborFinset v).card ≤ Δ) (hΔ1 : 1 ≤ Δ) (hd : 1 ≤ d) (A : Finset S) {p : ℝ}
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (loc : Ω → Finset S)
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω) {E : Ω → Prop}
    (hE : ∀ ω, E ω → ∃ C : Finset S, d ≤ C.card ∧ G.IsConnectedFinset C ∧ ¬ Disjoint C A ∧
      C.card ≤ 2 * (C ∩ loc ω).card) :
    Witnessed path (fun _ => p) (univ.map emb) E (clusterBound #A Δ d p) := by
  classical
  refine ⟨(BadFamily.halfBadAt G d A).image fun f => f.map emb, fun f hf => ?_, fun ω hω => ?_, ?_⟩
  · obtain ⟨g, -, rfl⟩ := mem_image.mp hf
    exact map_subset_map.2 (subset_univ g)
  · obtain ⟨f, hf, hfl⟩ := (BadFamily.not_avoiding_iff _ _).1
      (BadFamily.not_avoiding_halfBadAt_iff.2 (hE ω hω))
    exact ⟨f.map emb, mem_image_of_mem _ hf, (map_subset_map.2 hfl).trans (hloc ω)⟩
  · refine le_trans (le_of_eq ?_) (BadFamily.enumerator_halfBadAt_le hΔ hΔ1 hd A hp hr)
    rw [BadFamily.enumerator, sum_image fun _ _ _ _ h => map_injective emb h]
    simp [BadFamily.enumerator]

end SurfaceComputation
