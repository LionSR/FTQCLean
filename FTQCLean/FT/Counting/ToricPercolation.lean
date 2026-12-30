/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricDual
import FTQCLean.FT.Counting.AlphaPercolation
import FTQCLean.FT.Counting.ToricPlaneThreshold
import FTQCLean.FT.Counting.ToricSpacetimePolygon
import FTQCLean.FT.DecoderFailure
import FTQCLean.FT.Noise.Pushforward
import FTQCLean.FT.Noise.AdversarialExamples
import FTQCLean.Stabilizer.CSSCleaning
import QICLean.Algebra.Combinatorics.OverlapGraph

/-!
# Clusters of marked edges: percolation at low and at high error rates

In the decoding of a surface code every data error marks a spatial edge and every error of a
syndrome bit marks a temporal edge of a three-dimensional graph. A *cluster* is a set of marked
edges that is connected when edges sharing an endpoint are neighbours. This file proves the
qualitative picture of the clusters on the `L × L × T` graph of the toric code.

* **Low rates.** Marked clusters are small: in every graph of bounded degree the probability of a
  cluster of at least `t` edges decays exponentially in `t` when the rate is below a constant
  (`prob_cluster_ge_le`, `prob_cluster_spacetime_le`). On the `L × L` torus the probability that
  some closed walk of marked edges goes around the torus is at most
  `(4/3) L² (3 p) ^ L / (1 - 3 p)` for `p < 1/3` (`prob_wraps_le`).
* **Growing rates.** For independent marks the expectation of every increasing function of the set
  of marked edges, such as the size of the largest cluster, is increasing in every rate
  (`sum_mul_faultWeight_mono`, `sum_maxConnAlpha_mono`, `prob_wraps_mono`).
* **High rates.** If the spatial edges are marked independently with rate `p > 2/3`, then in every
  time slice and for each of the two spatial directions, with probability at least
  `1 - (4/3) L² (3 (1 - p)) ^ L / (1 - 3 (1 - p))` there is a cluster of marked edges that crosses
  all `L` parallel planes transverse to this direction, whatever the rate of the temporal edges is
  (`le_prob_spanning_cluster`). The bound tends to one as `L` grows (`tendsto_wrapBound`).

**Proof at high rates.** The lattice of a slice is its own dual. If the marked set contains no
closed walk around the torus in some direction, then by linear algebra over `F2` (the cleaning
argument for the toric code) the unmarked set supports a closed walk of the dual lattice around the
torus (`wraps_dualEdges_of_not_wraps`), and Peierls' argument bounds the probability that the `L`
or more edges of such a walk are all unmarked.

**Scope.** The rates `1/3` and `2/3` are bounds for the percolation transition of a slice, not its
exact position, which the source does not state either. The lattice is periodic, as in the toric
code; the planar lattice of the surface code with boundaries is not treated. The equivalence of the
case of perfect syndrome measurements with the random-bond Ising model is
`Toric.cosetProb_eq_rbimPartition`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 17.3.5 (the discussion of the clusters of marked edges and of the percolation transition).

## Main definitions

* `LabelledCycles.touchGraph`: two different edges are neighbours if they share an endpoint.
* `Toric.Percolation.Wraps`: a marked closed walk around the torus.
* `Toric.Percolation.CrossesCut`, `Toric.Percolation.slice`, `Toric.Percolation.wrapBound`.

## Main statements

* `Percolation.sum_mul_faultWeight_mono`, `Percolation.sum_maxConnAlpha_mono`
* `LabelledCycles.prob_cluster_ge_le`, `Toric.Percolation.prob_cluster_spacetime_le`
* `Toric.Percolation.wraps_dualEdges_of_not_wraps`
* `Toric.Percolation.prob_wraps_le`, `Toric.Percolation.prob_not_wraps_le`
* `Toric.Percolation.le_prob_spanning_cluster`, `Toric.Percolation.tendsto_wrapBound`
-/

open Finset LabelledCycles Filter Topology

/-! ### Monotonicity in the rates -/

namespace Percolation

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc]

/-- The expectation of `f` as an affine function of the rate of one location. -/
private theorem sum_mul_faultWeight_eq (p : Loc → ℝ) (a : Loc) (f : Finset Loc → ℝ) :
    ∑ Φ, f Φ * faultWeight p Φ =
      p a * ∑ V ∈ ({a} : Finset Loc)ᶜ.powerset, f (insert a V) *
          ((∏ l ∈ V, p l) * ∏ l ∈ ({a} : Finset Loc)ᶜ \ V, (1 - p l)) +
        (1 - p a) * ∑ V ∈ ({a} : Finset Loc)ᶜ.powerset, f V *
          ((∏ l ∈ V, p l) * ∏ l ∈ ({a} : Finset Loc)ᶜ \ V, (1 - p l)) := by
  have h1 := AdversarialExamples.sum_mul_faultWeight_split p {a}
    (fun U ↦ if a ∈ U then 1 else 0) fun V ↦ f (insert a V)
  have h2 := AdversarialExamples.sum_mul_faultWeight_split p {a}
    (fun U ↦ if a ∈ U then 0 else 1) f
  have hpow : ({a} : Finset Loc).powerset = {∅, {a}} := by
    ext U
    simp [subset_singleton_iff]
  have hne : (∅ : Finset Loc) ≠ {a} := (singleton_nonempty a).ne_empty.symm
  rw [hpow, sum_pair hne] at h1 h2
  simp only [notMem_empty, ite_false, zero_mul, mem_singleton, ite_true, prod_singleton,
    Finset.sdiff_self, prod_empty, mul_one, one_mul, zero_add, sdiff_empty, add_zero] at h1 h2
  rw [← h1, ← h2, ← sum_add_distrib]
  refine sum_congr rfl fun Φ _ ↦ ?_
  by_cases ha : a ∈ Φ
  · have h3 : insert a (Φ ∩ ({a} : Finset Loc)ᶜ) = Φ := by
      ext l
      by_cases hl : l = a <;> simp [hl, ha]
    simp [ha, h3]
  · simp [ha]

/-- Raising the rate of one location raises the expectation of every increasing function. -/
private theorem sum_mul_faultWeight_update_le {f : Finset Loc → ℝ} (hf : Monotone f) {p : Loc → ℝ}
    (hp0 : ∀ l, 0 ≤ p l) (hp1 : ∀ l, p l ≤ 1) {a : Loc} {r : ℝ} (hr : p a ≤ r) :
    ∑ Φ, f Φ * faultWeight p Φ ≤ ∑ Φ, f Φ * faultWeight (Function.update p a r) Φ := by
  rw [sum_mul_faultWeight_eq p a, sum_mul_faultWeight_eq (Function.update p a r) a]
  have hsame : ∀ V ∈ ({a} : Finset Loc)ᶜ.powerset,
      (∏ l ∈ V, Function.update p a r l) *
        ∏ l ∈ ({a} : Finset Loc)ᶜ \ V, (1 - Function.update p a r l) =
      (∏ l ∈ V, p l) * ∏ l ∈ ({a} : Finset Loc)ᶜ \ V, (1 - p l) := by
    intro V hV
    have hne : ∀ l ∈ ({a} : Finset Loc)ᶜ, l ≠ a := fun l hl h ↦
      (mem_compl.1 hl) (mem_singleton.2 h)
    refine congrArg₂ (· * ·) (prod_congr rfl fun l hl ↦ ?_) (prod_congr rfl fun l hl ↦ ?_)
    · exact Function.update_of_ne (hne l (mem_powerset.1 hV hl)) r p
    · rw [Function.update_of_ne (hne l (mem_sdiff.1 hl).1) r p]
  rw [sum_congr rfl fun V hV ↦ congrArg (f (insert a V) * ·) (hsame V hV),
    sum_congr rfl fun V hV ↦ congrArg (f V * ·) (hsame V hV), Function.update_self]
  have hle : ∑ V ∈ ({a} : Finset Loc)ᶜ.powerset, f V *
        ((∏ l ∈ V, p l) * ∏ l ∈ ({a} : Finset Loc)ᶜ \ V, (1 - p l)) ≤
      ∑ V ∈ ({a} : Finset Loc)ᶜ.powerset, f (insert a V) *
        ((∏ l ∈ V, p l) * ∏ l ∈ ({a} : Finset Loc)ᶜ \ V, (1 - p l)) :=
    sum_le_sum fun V _ ↦ mul_le_mul_of_nonneg_right (hf (subset_insert a V))
      (mul_nonneg (prod_nonneg fun l _ ↦ hp0 l) (prod_nonneg fun l _ ↦ sub_nonneg.2 (hp1 l)))
  nlinarith

/-- **Clusters grow with the rates.** For independent marks with rates `p l ≤ p' l` the expectation
of every increasing function of the set of marked locations is at most as large at the rates `p` as
at the rates `p'` (Gottesman, Section 17.3.5). -/
theorem sum_mul_faultWeight_mono {f : Finset Loc → ℝ} (hf : Monotone f) {p p' : Loc → ℝ}
    (hp0 : ∀ l, 0 ≤ p l) (hp : ∀ l, p l ≤ p' l) (hp1 : ∀ l, p' l ≤ 1) :
    ∑ Φ, f Φ * faultWeight p Φ ≤ ∑ Φ, f Φ * faultWeight p' Φ := by
  have key : ∀ s : Finset Loc, ∑ Φ, f Φ * faultWeight p Φ ≤
      ∑ Φ, f Φ * faultWeight (fun l ↦ if l ∈ s then p' l else p l) Φ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      refine ih.trans ?_
      have h := sum_mul_faultWeight_update_le hf (p := fun l ↦ if l ∈ s then p' l else p l)
        (fun l ↦ by split_ifs; exacts [(hp0 l).trans (hp l), hp0 l])
        (fun l ↦ by split_ifs; exacts [hp1 l, (hp l).trans (hp1 l)]) (a := a) (r := p' a)
        (by rw [ite_eq_right ha]; exact hp a)
      convert h using 4
      rename_i Φ _
      funext l
      by_cases hl : l = a
      · subst hl
        simp
      · simp [hl]
  have h := key univ
  simpa using h

/-- The probability of an increasing event is increasing in every rate. -/
theorem eventProb_faultWeight_mono {R : Finset Loc → Prop}
    (hR : ∀ Φ Ψ, Φ ⊆ Ψ → R Φ → R Ψ) {p p' : Loc → ℝ} (hp0 : ∀ l, 0 ≤ p l)
    (hp : ∀ l, p l ≤ p' l) (hp1 : ∀ l, p' l ≤ 1) :
    eventProb (faultWeight p) R ≤ eventProb (faultWeight p') R := by
  classical
  have h := sum_mul_faultWeight_mono (f := fun Φ ↦ if R Φ then 1 else 0) (fun Φ Ψ hle ↦ by
    by_cases h1 : R Φ
    · simp [h1, hR Φ Ψ hle h1]
    · simp only [h1, ite_false]
      split_ifs <;> norm_num) hp0 hp hp1
  rw [AdversarialExamples.eventProb_eq_sum_ite, AdversarialExamples.eventProb_eq_sum_ite]
  simpa [ite_mul] using h

/-- **The mean size of the largest cluster is increasing in every rate.** The locations are the
vertices of a graph `G` in which two are adjacent when they touch, and `G.maxConnAlpha 1 Φ` is the
largest number of elements of a connected set of marked locations. -/
theorem sum_maxConnAlpha_mono (G : SimpleGraph Loc) {p p' : Loc → ℝ} (hp0 : ∀ l, 0 ≤ p l)
    (hp : ∀ l, p l ≤ p' l) (hp1 : ∀ l, p' l ≤ 1) :
    ∑ Φ, (G.maxConnAlpha 1 Φ : ℝ) * faultWeight p Φ ≤
      ∑ Φ, (G.maxConnAlpha 1 Φ : ℝ) * faultWeight p' Φ := by
  refine sum_mul_faultWeight_mono (fun Φ Ψ hle ↦ ?_) hp0 hp hp1
  have h : G.maxConnAlpha 1 Φ ≤ G.maxConnAlpha 1 Ψ := by
    rcases Nat.eq_zero_or_pos (G.maxConnAlpha 1 Φ) with h0 | h1
    · rw [h0]
      exact Nat.zero_le _
    · obtain ⟨X, hX, hconn, hα⟩ := (G.le_maxConnAlpha_iff 1 Φ h1).1 le_rfl
      refine (G.le_maxConnAlpha_iff 1 Ψ h1).2 ⟨X, hX, hconn, hα.trans ?_⟩
      exact_mod_cast card_le_card (inter_subset_inter_left hle)
  exact_mod_cast h

end Percolation

/-! ### Clusters of marked edges in a graph of bounded degree -/

namespace LabelledCycles

variable {ι κ V V' : Type*}

/-- Two labelled edges touch if they are different and share an endpoint: the overlap graph of the
pairs of endpoints. A *cluster* of marked edges is a set of marked edges that is connected in this
graph. -/
abbrev touchGraph [DecidableEq V] (ends : ι → V × V) : SimpleGraph ι :=
  SimpleGraph.overlapGraph fun i ↦ {(ends i).1, (ends i).2}

theorem touchGraph_adj [DecidableEq V] {ends : ι → V × V} {i j : ι} :
    (touchGraph ends).Adj i j ↔ i ≠ j ∧ ∃ u, Incident ends i u ∧ Incident ends j u := by
  rw [SimpleGraph.overlapGraph_adj]
  refine and_congr_right fun _ ↦ exists_congr fun u ↦ ?_
  simp only [mem_inter, mem_insert, mem_singleton, Incident, eq_comm]

/-- If every vertex has at most `D` edges, every edge touches at most `2 D` others. -/
theorem card_neighborFinset_touchGraph_le [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (ends : ι → V × V) {D : ℕ} (deg : ∀ u, degreeIn ends univ u ≤ D) (i : ι) :
    ((touchGraph ends).neighborFinset i).card ≤ 2 * D := by
  have hsub : (touchGraph ends).neighborFinset i ⊆
      (univ.filter fun j ↦ Incident ends j (ends i).1) ∪
        univ.filter fun j ↦ Incident ends j (ends i).2 := by
    intro j hj
    obtain ⟨-, u, hu, hj'⟩ := touchGraph_adj.1 ((SimpleGraph.mem_neighborFinset _ _ _).1 hj)
    rw [mem_union, mem_filter, mem_filter]
    rcases hu with rfl | rfl
    exacts [Or.inl ⟨mem_univ _, hj'⟩, Or.inr ⟨mem_univ _, hj'⟩]
  have h1 : (univ.filter fun j ↦ Incident ends j (ends i).1).card ≤ D := deg _
  have h2 : (univ.filter fun j ↦ Incident ends j (ends i).2).card ≤ D := deg _
  have h3 := (card_le_card hsub).trans (card_union_le _ _)
  omega

/-- **Marked clusters are small at low rates** (Gottesman, Section 17.3.5). In a graph in which
every vertex has at most `D` edges, mark the edges at random with local stochastic noise of rate
`r`, where `2 e D r < 1`. The probability that some cluster of marked edges has at least `t ≥ 1`
edges is at most `|E| / (2 e D) (2 e D r) ^ t / (1 - 2 e D r)`. -/
theorem prob_cluster_ge_le [Fintype ι] [DecidableEq ι] [DecidableEq V] (ends : ι → V × V)
    {D t : ℕ} (hD : 1 ≤ D) (deg : ∀ u, degreeIn ends univ u ≤ D) (ht : 1 ≤ t)
    {w : Finset ι → ℝ} {r : ℝ} (h : IsLocalStochastic w fun _ ↦ r)
    (hr : Real.exp 1 * (2 * D) * r < 1) :
    eventProb w (fun F ↦ ∃ X ⊆ F, t ≤ X.card ∧ (touchGraph ends).IsConnectedFinset X) ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * (2 * D)) * (Real.exp 1 * (2 * D) * r) ^ t /
        (1 - Real.exp 1 * (2 * D) * r) := by
  classical
  have hcast : ((2 * D : ℕ) : ℝ) = 2 * D := by push_cast; rfl
  have hone : Real.exp (Real.binEntropy 1) * r ^ (1 : ℝ) = r := by simp
  have key := (touchGraph ends).prob_maxConnAlpha_ge_le (Δ := 2 * D) (t := t)
    (card_neighborFinset_touchGraph_le ends deg) (by omega) ht h one_pos le_rfl
    (by rw [hone, hcast]; exact hr)
  rw [hone, hcast] at key
  refine le_trans (le_of_eq ?_) key
  rw [← sum_filter_eq_eventProb]
  refine sum_congr (filter_congr fun F _ ↦ ?_) fun _ _ ↦ rfl
  rw [SimpleGraph.le_maxConnAlpha_iff _ _ _ ht]
  refine exists_congr fun X ↦ ?_
  have hsub : IsAlphaSubset 1 F X ↔ X ⊆ F := by
    rw [IsAlphaSubset, one_mul, Nat.cast_le]
    constructor
    · intro hc
      exact inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left hc)
    · intro hs
      rw [inter_eq_left.2 hs]
  rw [hsub]
  tauto

/-- A set of edges traversed by a walk is a cluster. -/
theorem isConnectedFinset_of_isWalkSet [DecidableEq ι] [DecidableEq V] {ends : ι → V × V}
    {C : Finset ι} (hC : IsWalkSet ends C) (hne : C.Nonempty) :
    (touchGraph ends).IsConnectedFinset C := by
  obtain ⟨u, l, hl, -, hlC⟩ := hC
  have key : ∀ (n : ℕ) (v : V) (prev : Option ι) (i : ι) (m : List ι),
      i :: m ∈ walks ends C n v prev → ∀ j ∈ i :: m, ∃ (hi : i ∈ C) (hj : j ∈ C),
        ((touchGraph ends).induce (C : Set ι)).Reachable ⟨i, hi⟩ ⟨j, hj⟩ := by
    intro n
    induction n with
    | zero => intro v prev i m hm; simp [walks] at hm
    | succ n ih =>
      intro v prev i m hm j hj
      rw [walks] at hm
      obtain ⟨i', hi', hm1⟩ := mem_biUnion.1 hm
      obtain ⟨m', hm', heq⟩ := mem_image.1 hm1
      obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      obtain ⟨hiC, -, -⟩ := mem_filter.1 hi'
      rcases List.mem_cons.1 hj with rfl | hj
      · exact ⟨hiC, hiC, SimpleGraph.Reachable.refl _⟩
      cases m' with
      | nil => simp at hj
      | cons k m'' =>
        obtain ⟨hk, hjC, hreach⟩ := ih _ _ _ _ hm' j hj
        refine ⟨hiC, hjC, SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) hreach⟩
        have hinc : Incident ends k (other ends i' v) ∧ some i' ≠ some k := by
          cases n with
          | zero => simp [walks] at hm'
          | succ n =>
            rw [walks] at hm'
            obtain ⟨k', hk', hm3⟩ := mem_biUnion.1 hm'
            obtain ⟨m3, -, heq⟩ := mem_image.1 hm3
            obtain ⟨rfl, -⟩ := List.cons.inj heq
            exact (mem_filter.1 hk').2
        exact touchGraph_adj.2
          ⟨fun h ↦ hinc.2 (congrArg some h), _, incident_other ends i' v, hinc.1⟩
  cases l with
  | nil => simp [← hlC] at hne
  | cons i m =>
    have hmem : ∀ j ∈ C, j ∈ i :: m := fun j hj ↦ List.mem_toFinset.1 (by rw [hlC]; exact hj)
    obtain ⟨hiC, -, -⟩ := key _ _ _ i m hl i (List.mem_cons_self ..)
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨i, hiC⟩, fun j ↦ ?_⟩
    exact (key _ _ _ i m hl j.val (hmem _ j.property)).2.2

/-- A map of edges that keeps touching edges touching carries clusters to clusters. -/
theorem isConnectedFinset_image [DecidableEq κ] [DecidableEq V] [DecidableEq V']
    {ends : ι → V × V} {ends' : κ → V' × V'}
    {f : ι → κ} (hf : ∀ i j, (touchGraph ends).Adj i j → (touchGraph ends').Adj (f i) (f j))
    {C : Finset ι} (hC : (touchGraph ends).IsConnectedFinset C) :
    (touchGraph ends').IsConnectedFinset (C.image f) := by
  let φ : touchGraph ends →g touchGraph ends' := ⟨f, fun {a b} h ↦ hf a b h⟩
  have hmaps : Set.MapsTo φ (C : Set ι) ((C.image f : Finset κ) : Set κ) :=
    fun i hi ↦ mem_coe.2 (mem_image_of_mem f hi)
  refine SimpleGraph.Connected.map (SimpleGraph.induceHom φ hmaps) ?_ hC
  rintro ⟨k, hk⟩
  obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hk)
  exact ⟨⟨i, hi⟩, rfl⟩

end LabelledCycles

/-! ### Closed walks around the torus -/

namespace Toric.Percolation

variable {L T : ℕ}

/-- The parity with which a chain crosses the cut `cut` in one direction: the first direction for
`true`, the second for `false`. -/
def windingAlong (o : Bool) (cut : Site L) : (Edge L → F2) →ₗ[F2] F2 :=
  (if o then LinearMap.fst F2 F2 F2 else LinearMap.snd F2 F2 F2) ∘ₗ winding cut

/-- The unit vector of the direction `o`. -/
private def unit (o : Bool) : F2 × F2 := if o then (1, 0) else (0, 1)

private theorem windingAlong_eq (o : Bool) (cut : Site L) (e : Edge L → F2) :
    windingAlong o cut e =
      (winding cut e).1 * (unit o).1 + (winding cut e).2 * (unit o).2 := by
  cases o <;> simp [windingAlong, unit]

private theorem windingAlong_ne_zero {o : Bool} {cut : Site L} {e : Edge L → F2}
    (h : windingAlong o cut e ≠ 0) : winding cut e ≠ 0 := by
  intro h0
  rw [windingAlong_eq, h0] at h
  simp at h

/-- The edge `q` crosses the `i`-th of the `L` parallel cuts that are transverse to the
direction `o`. -/
def CrossesCut (o : Bool) (i : Fin L) (q : Edge L) : Prop :=
  if o then ∃ j, q = .inl (i, j) else ∃ j, q = .inr (j, i)

/-- **A marked closed walk around the torus.** The marked set `F` contains the edges of a closed
walk that crosses every cut transverse to the direction `o` an odd number of times. -/
def Wraps (o : Bool) (F : Finset (Edge L)) : Prop :=
  ∃ C ⊆ F, IsWalkSet edgeEnds C ∧ boundary (F2.indicator C) = 0 ∧
    ∀ cut, windingAlong o cut (F2.indicator C) = 1

theorem Wraps.mono {o : Bool} {F G : Finset (Edge L)} (h : F ⊆ G) (hF : Wraps o F) : Wraps o G := by
  obtain ⟨C, hC, h1⟩ := hF
  exact ⟨C, hC.trans h, h1⟩

/-- A closed walk around the torus meets every one of the `L` parallel cuts. -/
theorem exists_mem_crossesCut {o : Bool} {C : Finset (Edge L)}
    (hC : ∀ cut, windingAlong o cut (F2.indicator C) = 1) (i : Fin L) :
    ∃ q ∈ C, CrossesCut o i q := by
  have h := hC (i, i)
  by_contra hno
  push Not at hno
  refine one_ne_zero (h.symm.trans ?_)
  cases o with
  | true =>
    simp only [windingAlong, winding, ite_true, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.fst_apply]
    refine sum_eq_zero fun j _ ↦ ?_
    rw [F2.indicator_apply, ite_eq_right fun hq ↦ hno _ hq (by simp [CrossesCut])]
  | false =>
    simp only [windingAlong, winding, Bool.false_eq_true, ite_false, LinearMap.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.snd_apply]
    refine sum_eq_zero fun j _ ↦ ?_
    rw [F2.indicator_apply, ite_eq_right fun hq ↦ hno _ hq (by simp [CrossesCut])]

private theorem isRelClosed_iff [NeZero L] (S : Finset (Edge L)) :
    IsRelClosed edgeEnds (fun _ ↦ False) S ↔ boundary (F2.indicator S) = 0 := by
  rw [boundary_indicator]
  exact ⟨fun h ↦ funext fun v ↦ h v id, fun h v _ ↦ (congrFun h v).trans rfl⟩

/-- A closed chain of odd crossing parity whose edges are all marked contains a closed walk around
the torus. -/
theorem wraps_of_closed (hL : 2 ≤ L) {o : Bool} {F : Finset (Edge L)} {e : Edge L → F2}
    (hF : ∀ q, e q ≠ 0 → q ∈ F) (hc : boundary e = 0) {cut : Site L}
    (hw : windingAlong o cut e ≠ 0) : Wraps o F := by
  have : NeZero L := ⟨by omega⟩
  have he : F2.indicator (F2.support e) = e := F2.indicator_support e
  obtain ⟨C, hCS, hcl, hwalk, hne⟩ := exists_relPolygon_of_additive edgeEnds (fun _ ↦ False)
    (fun S ↦ windingAlong o cut (F2.indicator S))
    (fun A B hAB ↦ by rw [← F2.indicator_add_indicator hAB, map_add]) (F2.support e)
    (fun q _ ↦ edgeEnds_ne hL q) ((isRelClosed_iff _).2 (by rw [he, hc])) (by rwa [he])
  have hC0 := (isRelClosed_iff C).1 hcl
  refine ⟨C, fun q hq ↦ hF q ?_, hwalk, hC0, fun cut' ↦ ?_⟩
  · have := hCS hq
    simpa [F2.support] using this
  · rw [windingAlong_eq, winding_eq_of_closed hL cut' cut hC0, ← windingAlong_eq]
    exact (F2.eq_zero_or_eq_one _).resolve_left hne

/-! ### Duality -/

/-- The edges of the dual lattice that cross the edges of `F`, in the coordinates of the original
lattice. -/
def dualEdges (F : Finset (Edge L)) : Finset (Edge L) :=
  F.map (hgpSwapEquiv (Fin L) (Fin L) (Fin L) (Fin L)).toEmbedding

private theorem swap_swap (q : Edge L) :
    hgpSwapEquiv (Fin L) (Fin L) (Fin L) (Fin L)
      (hgpSwapEquiv (Fin L) (Fin L) (Fin L) (Fin L) q) = q := by
  cases q <;> rfl

theorem mem_dualEdges {F : Finset (Edge L)} {q : Edge L} :
    q ∈ dualEdges F ↔ hgpSwapEquiv (Fin L) (Fin L) (Fin L) (Fin L) q ∈ F := by
  rw [dualEdges, Finset.mem_map]
  constructor
  · rintro ⟨q', hq', rfl⟩
    simpa [swap_swap] using hq'
  · intro h
    exact ⟨_, h, swap_swap q⟩

theorem dualEdges_dualEdges (F : Finset (Edge L)) : dualEdges (dualEdges F) = F := by
  ext q
  rw [mem_dualEdges, mem_dualEdges, swap_swap]

theorem subset_dualEdges_iff {S F : Finset (Edge L)} : S ⊆ dualEdges F ↔ dualEdges S ⊆ F := by
  constructor
  · intro h q hq
    have := mem_dualEdges.1 (h (mem_dualEdges.1 hq))
    rwa [swap_swap] at this
  · intro h q hq
    exact mem_dualEdges.2 (h (mem_dualEdges.2 (by rwa [swap_swap])))

/-- Intersecting any chain with a dual loop reads a linear combination of its two
winding bits. This includes their parity as well as each individual bit. -/
theorem dotProduct_dualLoops (cut : Site L) (e : Edge L → F2) (v : F2 × F2) :
    e ⬝ᵥ dualLoops cut v = (winding cut e).1 * v.1 + (winding cut e).2 * v.2 := by
  have h : e ⬝ᵥ dualLoops cut v = dualChain e ⬝ᵥ loops cut.swap v :=
    ((hgpSwapEquiv (Fin L) (Fin L) (Fin L) (Fin L)).sum_comp
      fun q ↦ e q * dualLoops cut v q).symm.trans <|
        sum_congr rfl fun q _ ↦ by
          change _ * loops cut.swap v _ = _
          rw [swap_swap]
          rfl
  rw [h, dotProduct_loops]
  simp only [dualWinding, dualChain_dualChain, Prod.swap_swap]

/-- **Duality for a logical parity.** If every closed chain in the marked set
has zero intersection with a given dual loop, the unmarked edges carry its
dual homology class. In particular, they wrap in each of its nonzero directions. -/
theorem wraps_dualEdges_of_no_pairing (hL : 2 ≤ L) (cut : Site L) (v : F2 × F2)
    {o : Bool} (hv : (if o then v.1 else v.2) ≠ 0) {F : Finset (Edge L)}
    (h : ∀ e : Edge L → F2, (∀ q, e q ≠ 0 → q ∈ F) → boundary e = 0 →
      e ⬝ᵥ dualLoops cut v = 0) : Wraps o (dualEdges Fᶜ) := by
  have hc : dualLoops cut v ∈
      ((toricCode L hL).C_X.dual ⊓ LinearCode.supp (F : Set (Edge L))).dual := by
    refine LinearCode.mem_dual.2 fun e he ↦ h e ?_ ((mem_dual_xStabilizers_iff hL e).1 he.1)
    intro q hq
    by_contra hqF
    exact hq (he.2 q hqF)
  rw [LinearCode.dual_inf, LinearCode.dual_dual, LinearCode.dual_supp] at hc
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 hc
  have hyx : y + dualLoops cut v ∈ (toricCode L hL).C_X := by
    rw [← hxy, add_left_comm, F2.vec_add_self, add_zero]
    exact hx
  obtain ⟨hb, hw⟩ := (xCorrection_iff hL cut y _).1 hyx
  have hy0 : boundary (dualChain y) = 0 := by
    funext v
    have h1 := congrFun hb v.swap
    simp only [plaquetteBoundary, dualLoops, dualChain_dualChain, boundary_loops,
      Prod.swap_swap] at h1
    exact h1
  refine wraps_of_closed hL (e := dualChain y) (fun q hq ↦ ?_) hy0 (cut := cut.swap) ?_
  · rw [mem_dualEdges, mem_compl]
    intro hqF
    exact hq (hy _ fun hq' ↦ hq' hqF)
  · have h2 : winding cut.swap (dualChain y) = v := by
      change dualWinding cut y = _
      rw [hw]
      simp only [dualWinding, dualLoops, dualChain_dualChain, winding_loops]
    rw [windingAlong_eq, h2]
    cases o <;> simpa [unit] using hv

/-- **Duality of clusters on the torus.** If no closed walk of marked edges goes around the torus in
the direction `o`, some closed walk of the dual lattice that crosses only unmarked edges does. -/
theorem wraps_dualEdges_of_not_wraps (hL : 2 ≤ L) {o : Bool} {F : Finset (Edge L)}
    (h : ¬ Wraps o F) : Wraps o (dualEdges Fᶜ) := by
  classical
  let cut : Site L := (⟨0, by omega⟩, ⟨0, by omega⟩)
  refine wraps_dualEdges_of_no_pairing hL cut (unit o) (by cases o <;> simp [unit]) ?_
  intro e he hc
  rw [dotProduct_dualLoops, ← windingAlong_eq]
  exact of_not_not fun hne ↦ h (wraps_of_closed hL he hc hne)

/-! ### Probabilities -/

/-- The bound for the probability of a closed walk of `L` or more marked edges among the `2 L²`
edges of the torus: `(4/3) L² (3 r) ^ L / (1 - 3 r)`. -/
noncomputable def wrapBound (L : ℕ) (r : ℝ) : ℝ := 4 / 3 * L ^ 2 * (3 * r) ^ L / (1 - 3 * r)

/-- The bound tends to zero as the lattice grows, for every rate below `1/3`. -/
theorem tendsto_wrapBound {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 3) :
    Tendsto (fun L : ℕ ↦ wrapBound L r) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (r := 3 * r) (by positivity)
    (by linarith)).const_mul (4 / 3 / (1 - 3 * r))
  rw [mul_zero] at h
  refine h.congr fun L ↦ ?_
  unfold wrapBound
  ring

/-- **No cluster goes around the torus at low rates.** For local stochastic marks of rate
`r < 1/3`, the probability that some closed walk of marked edges goes around the torus in the
direction `o` is at most `(4/3) L² (3 r) ^ L / (1 - 3 r)`. -/
theorem prob_wraps_le (hL : 2 ≤ L) {w : Finset (Edge L) → ℝ} {r : ℝ}
    (h : IsLocalStochastic w fun _ ↦ r) (hr : r < 1 / 3) (o : Bool) :
    eventProb w (Wraps o) ≤ wrapBound L r := by
  classical
  have : NeZero L := ⟨by omega⟩
  let cut : Site L := (0, 0)
  have hr0 : 0 ≤ r := h.rate_nonneg (.inl (0, 0))
  have key := sum_le_of_walk_witness edgeEnds (univ : Finset (Edge L)) (D := 3) (by norm_num)
    degreeIn_edgeEnds_le_four (fun q _ ↦ edgeEnds_ne hL q) w h.nonneg (Wraps o) (fun C F ↦ C ⊆ F)
    (u := r) hr0 (by push_cast; linarith) (L := L) (by omega)
    (fun F ⟨C, hCF, hwalk, hcl, hw⟩ ↦ ⟨C, subset_univ _, hwalk,
      card_le_of_winding hL cut hcl
        (windingAlong_ne_zero (o := o) (by rw [hw cut]; exact one_ne_zero)), hCF⟩)
    (fun C _ ↦ (h.sum_superset_le C).trans_eq (prod_const r))
  rw [← sum_filter_eq_eventProb]
  refine key.trans (le_of_eq ?_)
  simp only [wrapBound, card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

/-- Transport any bound for wrapping to the complementary dual lattice. -/
theorem prob_dual_wraps_le {w : Finset (Edge L) → ℝ} {r b : ℝ}
    (h : IsLocalStochastic (fun F ↦ w Fᶜ) fun _ ↦ r) (o : Bool)
    (bound : ∀ w' : Finset (Edge L) → ℝ, IsLocalStochastic w' (fun _ ↦ r) →
      eventProb w' (Wraps o) ≤ b) :
    eventProb w (fun F ↦ Wraps o (dualEdges Fᶜ)) ≤ b := by
  classical
  let e : Finset (Edge L) ≃ Finset (Edge L) :=
    { toFun := fun G ↦ (dualEdges G)ᶜ
      invFun := fun G ↦ dualEdges Gᶜ
      left_inv := fun G ↦ by simp [dualEdges_dualEdges]
      right_inv := fun G ↦ by simp [dualEdges_dualEdges] }
  have hdual : IsLocalStochastic (fun G ↦ w (e G)) fun _ ↦ r := by
    refine ⟨fun G ↦ h.nonneg (dualEdges G), ?_, fun S ↦ ?_⟩
    · rw [e.sum_comp w, ← h.sum_eq_one]
      exact (Equiv.sum_comp (Function.Involutive.toPerm compl compl_involutive) w).symm
    · have h1 := h.sum_superset_le (dualEdges S)
      have hcard : (dualEdges S).card = S.card := card_map _
      rw [prod_const, hcard, ← prod_const] at h1
      refine le_trans (le_of_eq ?_) h1
      rw [sum_filter, sum_filter]
      refine Fintype.sum_equiv
        ⟨dualEdges, dualEdges, dualEdges_dualEdges, dualEdges_dualEdges⟩ _ _ fun G ↦ ?_
      have hiff : S ⊆ G ↔ dualEdges S ⊆ dualEdges G := by
        rw [subset_dualEdges_iff, dualEdges_dualEdges]
      simp only [Equiv.coe_fn_mk, ← hiff]
      rfl
  refine le_trans (le_of_eq ?_) (bound _ hdual)
  rw [AdversarialExamples.eventProb_eq_sum_ite, AdversarialExamples.eventProb_eq_sum_ite,
    ← e.sum_comp]
  refine sum_congr rfl fun G _ ↦ ?_
  have : dualEdges (e G)ᶜ = G := e.left_inv G
  rw [this]

/-- **A cluster goes around the torus at high rates.** If the unmarked edges are local stochastic
with rate `r < 1/3`, as for independent marks of rate above `2/3`, then with probability at least
`1 - (4/3) L² (3 r) ^ L / (1 - 3 r)` some closed walk of marked edges goes around the torus in the
direction `o`. -/
theorem prob_not_wraps_le (hL : 2 ≤ L) {w : Finset (Edge L) → ℝ} {r : ℝ}
    (h : IsLocalStochastic (fun F ↦ w Fᶜ) fun _ ↦ r) (hr : r < 1 / 3) (o : Bool) :
    eventProb w (fun F ↦ ¬ Wraps o F) ≤ wrapBound L r := by
  have hw (F : Finset (Edge L)) : 0 ≤ w F := by simpa using h.nonneg Fᶜ
  exact (eventProb_mono hw fun _ hF ↦ wraps_dualEdges_of_not_wraps hL hF).trans
    (prob_dual_wraps_le h o fun _ h' ↦ prob_wraps_le hL h' hr o)

/-- For independent marks of rates `p l`, the unmarked locations are independent with rates
`1 - p l`. -/
theorem isLocalStochastic_faultWeight_compl {Loc : Type*} [Fintype Loc] [DecidableEq Loc]
    {p : Loc → ℝ} (hp0 : ∀ l, 0 ≤ p l) (hp1 : ∀ l, p l ≤ 1) :
    IsLocalStochastic (fun F ↦ faultWeight p Fᶜ) fun l ↦ 1 - p l := by
  have h := isLocalStochastic_faultWeight (p := fun l ↦ 1 - p l)
    (fun l ↦ sub_nonneg.2 (hp1 l)) fun l ↦ sub_le_self _ (hp0 l)
  convert h using 2 with F
  simp only [faultWeight, compl_compl, sub_sub_cancel]
  ring

/-! ### The three-dimensional graph -/

open Toric.Spacetime

/-- The marked spatial edges of the time slice `t` of the three-dimensional graph. -/
def slice (t : Fin T) (F : Finset (Location L T)) : Finset (Edge L) :=
  (F.toLeft.filter fun x ↦ x.1 = t).image Prod.snd

theorem mem_slice {t : Fin T} {F : Finset (Location L T)} {q : Edge L} :
    q ∈ slice t F ↔ .inl (t, q) ∈ F := by
  simp only [slice, mem_image, mem_filter, mem_toLeft]
  constructor
  · rintro ⟨⟨s, q'⟩, ⟨h, rfl⟩, rfl⟩
    exact h
  · intro h
    exact ⟨(t, q), ⟨h, rfl⟩, rfl⟩

/-- **Every time slice has a cluster around the torus at high rates.** If the unmarked edges of the
three-dimensional graph are local stochastic and the rate is at most `r < 1/3` on the spatial edges
of the slice `t`, then with probability at least `1 - (4/3) L² (3 r) ^ L / (1 - 3 r)` some closed
walk of marked edges of this slice goes around the torus in the direction `o`. The rates of the
temporal edges are arbitrary. -/
theorem prob_not_wraps_slice_le (hL : 2 ≤ L) {w : Finset (Location L T) → ℝ}
    {ρ : Location L T → ℝ} (h : IsLocalStochastic (fun F ↦ w Fᶜ) ρ) {r : ℝ} (hr : r < 1 / 3)
    (t : Fin T) (hρ : ∀ q, ρ (.inl (t, q)) ≤ r) (o : Bool) :
    eventProb w (fun F ↦ ¬ Wraps o (slice t F)) ≤ wrapBound L r := by
  classical
  have hr0 : 0 ≤ r := (h.rate_nonneg _).trans (hρ (.inl (⟨0, by omega⟩, ⟨0, by omega⟩)))
  let f : Location L T → Option (Edge L) :=
    Sum.elim (fun x ↦ if x.1 = t then some x.2 else none) fun _ ↦ none
  have hf : ∀ l q, f l = some q ↔ l = .inl (t, q) := by
    rintro (⟨s, q'⟩ | ⟨s, v⟩) q
    · by_cases hs : s = t <;> simp [f, hs]
    · simp [f]
  have hlab : ∀ F, labelSet f F = slice t F := fun F ↦ by
    ext q
    simp only [mem_labelSet, mem_slice, hf]
    exact ⟨fun ⟨l, hl, h⟩ ↦ h ▸ hl, fun h ↦ ⟨_, h, rfl⟩⟩
  have hcompl : ∀ F : Finset (Location L T), slice t Fᶜ = (slice t F)ᶜ := fun F ↦ by
    ext q
    simp [mem_slice]
  have hpush := (h.pushWeight f).mono (q := fun _ ↦ r) fun q ↦
    sum_fiber_le hr0 (fun l l' h1 h2 ↦ ((hf l q).1 h1).trans ((hf l' q).1 h2).symm)
      fun l hl ↦ by rw [(hf l q).1 hl]; exact hρ q
  have key := prob_not_wraps_le hL (w := fun G ↦ pushWeight f (fun F ↦ w Fᶜ) Gᶜ) (r := r)
    (by simpa only [compl_compl] using hpush) hr o
  refine le_trans (le_of_eq ?_) key
  have h1 : eventProb (fun G ↦ pushWeight f (fun F ↦ w Fᶜ) Gᶜ) (fun G ↦ ¬ Wraps o G) =
      ∑ G with ¬ Wraps o Gᶜ, pushWeight f (fun F ↦ w Fᶜ) G := by
    rw [AdversarialExamples.eventProb_eq_sum_ite, sum_filter]
    refine Fintype.sum_equiv (Function.Involutive.toPerm compl compl_involutive) _ _ fun G ↦ ?_
    simp
  rw [h1, sum_pushWeight, AdversarialExamples.eventProb_eq_sum_ite, sum_filter]
  refine Fintype.sum_equiv (Function.Involutive.toPerm compl compl_involutive) _ _ fun F ↦ ?_
  simp [hlab, hcompl]

private theorem incident_linkEnds (t : Fin T) (q : Edge L) (v : Site L)
    (h : Incident edgeEnds q v) :
    Incident linkEnds (.inl (t, q) : Location L T) (t.castSucc, v) := by
  rcases q with ⟨a, b⟩ | ⟨a, b⟩
  · rcases h with h | h
    exacts [Or.inr (Prod.ext rfl h), Or.inl (Prod.ext rfl h)]
  · rcases h with h | h
    exacts [Or.inl (Prod.ext rfl h), Or.inr (Prod.ext rfl h)]

/-- A closed walk around one slice is a cluster of the three-dimensional graph that crosses all `L`
parallel planes transverse to the direction `o`. -/
theorem exists_spanning_cluster {o : Bool} {t : Fin T} {F : Finset (Location L T)} (hL : 0 < L)
    (h : Wraps o (slice t F)) :
    ∃ X ⊆ F, (touchGraph linkEnds).IsConnectedFinset X ∧
      ∀ i : Fin L, ∃ q, CrossesCut o i q ∧ .inl (t, q) ∈ X := by
  classical
  obtain ⟨C, hCF, hwalk, -, hw⟩ := h
  obtain ⟨q₀, hq₀, -⟩ := exists_mem_crossesCut hw ⟨0, hL⟩
  refine ⟨C.image fun q ↦ .inl (t, q), fun l hl ↦ ?_, ?_, fun i ↦ ?_⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 hl
    exact mem_slice.1 (hCF hq)
  · refine isConnectedFinset_image (ends := edgeEnds)
      (fun a b hab ↦ touchGraph_adj.2 ⟨fun h ↦ hab.1 ?_, ?_⟩)
      (isConnectedFinset_of_isWalkSet hwalk ⟨q₀, hq₀⟩)
    · simpa using h
    · obtain ⟨-, v, ha, hb⟩ := touchGraph_adj.1 hab
      exact ⟨_, incident_linkEnds t a v ha, incident_linkEnds t b v hb⟩
  · obtain ⟨q, hq, hi⟩ := exists_mem_crossesCut hw i
    exact ⟨q, hi, mem_image_of_mem _ hq⟩

/-- **The percolation picture of Gottesman, Section 17.3.5, at high rates.** Mark the spatial edges
of the three-dimensional `L × L × T` graph independently with a rate `p > 2/3` and the temporal
edges with an arbitrary rate `q`. For every time `t` and both directions, with probability at least
`1 - (4/3) L² (3 (1 - p)) ^ L / (1 - 3 (1 - p))` there is a cluster of marked edges that crosses
all `L` parallel planes, from one end of the lattice to the other. -/
theorem le_prob_spanning_cluster (hL : 2 ≤ L) {p q : ℝ} (hp : 2 / 3 < p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : Fin T) (o : Bool) :
    1 - wrapBound L (1 - p) ≤
      eventProb (faultWeight (Sum.elim (fun _ ↦ p) fun _ ↦ q : Location L T → ℝ)) (fun F ↦
        ∃ X ⊆ F, (touchGraph linkEnds).IsConnectedFinset X ∧
          ∀ i : Fin L, ∃ q, CrossesCut o i q ∧ .inl (t, q) ∈ X) := by
  have h0 : ∀ l : Location L T, 0 ≤ Sum.elim (fun _ ↦ p) (fun _ ↦ q) l := by
    rintro (_ | _)
    exacts [by simp only [Sum.elim_inl]; linarith, hq0]
  have h1 : ∀ l : Location L T, Sum.elim (fun _ ↦ p) (fun _ ↦ q) l ≤ 1 := by
    rintro (_ | _)
    exacts [hp1, hq1]
  have hls := isLocalStochastic_faultWeight h0 h1
  have key := prob_not_wraps_slice_le hL (isLocalStochastic_faultWeight_compl h0 h1)
    (r := 1 - p) (by linarith) t (fun _ ↦ le_rfl) o
  have hsum := AdversarialExamples.eventProb_add_not
    (faultWeight (Sum.elim (fun _ ↦ p) fun _ ↦ q : Location L T → ℝ)) (fun _ ↦ True)
    fun F ↦ Wraps o (slice t F)
  have htot : eventProb (faultWeight (Sum.elim (fun _ ↦ p) fun _ ↦ q : Location L T → ℝ))
      (fun _ ↦ True) = 1 := by
    rw [AdversarialExamples.eventProb_eq_sum_ite]
    simpa using hls.sum_eq_one
  simp only [true_and] at hsum
  rw [htot] at hsum
  refine le_trans ?_ (eventProb_mono hls.nonneg fun F hF ↦
    exists_spanning_cluster (by omega) hF)
  linarith

/-- **The percolation picture at low rates.** Mark the edges of the three-dimensional
`L × L × T` graph with local stochastic noise of rate at most `r`, with `12 e r < 1`. The
probability that some cluster of marked edges has at least `t ≥ 1` edges is at most
`3 L² T / (12 e) (12 e r) ^ t / (1 - 12 e r)`. -/
theorem prob_cluster_spacetime_le (hL : 2 ≤ L) {w : Finset (Location L T) → ℝ} {r : ℝ}
    (h : IsLocalStochastic w fun _ ↦ r) (hr : Real.exp 1 * 12 * r < 1) {t : ℕ} (ht : 1 ≤ t) :
    eventProb w (fun F ↦ ∃ X ⊆ F, t ≤ X.card ∧ (touchGraph linkEnds).IsConnectedFinset X) ≤
      (3 * L ^ 2 * T) / (Real.exp 1 * 12) * (Real.exp 1 * 12 * r) ^ t /
        (1 - Real.exp 1 * 12 * r) := by
  have h12 : Real.exp 1 * (2 * ((6 : ℕ) : ℝ)) = Real.exp 1 * 12 := by norm_num
  have key := prob_cluster_ge_le linkEnds (D := 6) (by norm_num) (degreeIn_le_six hL) ht h
    (by rw [h12]; exact hr)
  rw [h12] at key
  refine key.trans (le_of_eq ?_)
  congr 3
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

/-- For independent marks, the probability of a closed walk around the torus is increasing in every
rate. -/
theorem prob_wraps_mono (o : Bool) {p p' : Edge L → ℝ} (hp0 : ∀ q, 0 ≤ p q)
    (hp : ∀ q, p q ≤ p' q) (hp1 : ∀ q, p' q ≤ 1) :
    eventProb (faultWeight p) (Wraps o) ≤ eventProb (faultWeight p') (Wraps o) :=
  _root_.Percolation.eventProb_faultWeight_mono (fun _ _ h hF ↦ hF.mono h) hp0 hp hp1

end Toric.Percolation
