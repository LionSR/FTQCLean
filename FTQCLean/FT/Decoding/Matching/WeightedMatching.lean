/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.Matching.MinCostDecoder
import FTQCLean.FT.Noise.TailBounds.EventProb
import FTQCLean.FT.Noise.Models.Pushforward
import FTQCLean.ForMathlib.Combinatorics.Walks.NonBacktrackingWords
import FTQCLean.ForMathlib.Combinatorics.Walks.StepWords
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import FTQCLean.FT.Counting.Peierls

/-!
# Weighted matching on a lattice matching graph

In many memory experiments every fault flips the two detectors at the ends of an edge (a *link*) of
a *matching graph*. We place the detectors at vertices of a lattice `V` (an abelian group) and add
two sets `A` and `B` of virtual boundary vertices; the observable counts the edge ends in `A`. A
residual error of a decoder that flips the observable then contains a path of links from `A` to
`B`.

Let every link `e` have rate at most `ε e`, and let the decoder minimize the total cost `-log (ε e)`
of its correction. At least half of the cost of the path lies on links that occurred. A given path
with links `e` therefore has probability at most `∏ 2 √(ε e)`, and the non-backtracking paths are
counted with these weights (`NBWord.sum_words_le`). The failure probability decays exponentially in
the distance if, for some `ρ < 1`, the sum of `2 √(ε e) / (ρ + 2 √(ε e))` over the links `e` at a
vertex is at most `1` for every vertex.

This refines the counting argument of Fowler (`1206.0800v2`), which uses the number of neighbours of
a vertex and the largest rate of a link. That argument is the case of equal rates.

The links at the boundary may have rates larger by a constant factor `κ`, because a shortest path
from `A` to `B` contains at most two of them.

## Main definitions

* `MatchingGraph P V`: a placement of the detectors of `P` in `V`, and the link of every fault.
* `MatchingGraph.linkCost ε`: the cost `-log` of the rate of the link of a fault.

## Main statements

* `MatchingGraph.exists_halfFaulty_path`: a logical error of a minimum-cost decoder contains a path
  from `A` to `B` with half of its cost on links that occurred.
* `MatchingGraph.prob_logicalFail_le`: the bound
  `|S| κ² K ρ ^ (d - 1) / (1 - ρ)` on the probability of a logical error.
-/

open Finset Matrix

/-- A **lattice matching graph** for the distance problem `P` (a detector error model): every fault
`μ` has a link `lab μ`, an edge between two vertices of `V`, or no effect. The detector `d` sits at
`pos d` and is flipped by the links that end there. The observables are flipped by the links with
one end in `A`. Every other vertex that is the end of a link is a detector or lies in `B`. -/
structure MatchingGraph {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
    (P : DistProblem Con Obs ι) (V : Type*) where
  /-- The position of a detector. -/
  pos : Con → V
  /-- The virtual vertices on the side of the boundary where the observable is read. -/
  A : Set V
  /-- The virtual vertices on the other side of the boundary. -/
  B : Set V
  /-- The link of a fault, or `none` for a fault without effect. -/
  lab : ι → Option (Sym2 V)
  /-- A detector is flipped by the links that end at its position. -/
  H_eq : ∀ d μ, P.H d μ = (lab μ).elim 0 (Sym2.incidence {pos d})
  /-- An observable is flipped by the links with one end in `A`. -/
  L_eq : ∀ o μ, P.L o μ = (lab μ).elim 0 (Sym2.incidence A)
  /-- The end of a link is a detector or a boundary vertex. -/
  interior : ∀ μ e, lab μ = some e → ∀ v ∈ e, v ∉ A → v ∉ B → ∃ d, pos d = v
  /-- Detectors are not boundary vertices. -/
  pos_notMem : ∀ d, pos d ∉ A ∪ B

namespace MatchingGraph

variable {Con Obs ι V : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
  {P : DistProblem Con Obs ι}

/-- The cost of a fault: `-log` of the rate of its link, and `0` for a fault without effect. -/
noncomputable def linkCost (G : MatchingGraph P V) (ε : Sym2 V → ℝ) (μ : ι) : ℝ :=
  (G.lab μ).elim 0 fun e => -Real.log (ε e)

/-- Sums over faults of functions of the links are sums over the links that occur an odd number of
times. -/
theorem exists_oddLinks (lab : ι → Option (Sym2 V)) (r : ι → F2) :
    ∃ R : Finset (Sym2 V), (∀ e ∈ R, ∃ μ, r μ ≠ 0 ∧ lab μ = some e) ∧
      R.card ≤ Fintype.card ι ∧
      ∀ g : Sym2 V → F2, ∑ μ, (lab μ).elim 0 g * r μ = ∑ e ∈ R, g e := by
  classical
  set I : Finset (Sym2 V) := univ.biUnion fun μ => (lab μ).toFinset
  refine ⟨I.filter fun e => ∑ μ with lab μ = some e, r μ ≠ 0, fun e he => ?_, ?_, fun g => ?_⟩
  · obtain ⟨μ, hμ, hne⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.1 he).2
    exact ⟨μ, hne, (mem_filter.1 hμ).2⟩
  · refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
    calc ∑ μ, (lab μ).toFinset.card ≤ ∑ _μ : ι, 1 :=
          sum_le_sum fun μ _ => by cases lab μ <;> simp
      _ = Fintype.card ι := by simp
  · have h1 : ∀ μ, (lab μ).elim 0 g * r μ = ∑ e ∈ I, if lab μ = some e then g e * r μ else 0 := by
      intro μ
      cases hμ : lab μ with
      | none => simp
      | some e =>
        have he : e ∈ I := mem_biUnion.2 ⟨μ, mem_univ μ, by simp [hμ]⟩
        simp [he]
    rw [sum_congr rfl fun μ _ => h1 μ, sum_comm, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_filter, ← mul_sum]
    rcases F2.eq_zero_or_eq_one (∑ μ with lab μ = some e, r μ) with h | h <;> simp [h]

variable [AddCommGroup V] (G : MatchingGraph P V) {ε : Sym2 V → ℝ}

/-- The endpoint in `B` is reached for the first time at the last
step, and no vertex of the walk is repeated. -/
def SimpleCrossing (B : Set V) (a : V) (l : List V) : Prop :=
  (stepVertices a l).Nodup ∧ a + l.sum ∈ B ∧
    ∀ v ∈ stepVertices a l, v ∈ B → v = a + l.sum

open Classical in
/-- **A logical error of a minimum-cost decoder contains a path from `A` to `B` with half of its
cost on links that occurred.** -/
theorem exists_halfFaulty_simple_path [DecidableEq ι] [DecidableEq V] {steps : Finset V}
    (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    (hε1 : ∀ μ e, G.lab μ = some e → ε e ≤ 1) (hε0 : ∀ μ e, G.lab μ = some e → 0 < ε e)
    {h : V →+ ℤ} (hh : ∀ x ∈ steps, h x ≤ 1) {d : ℕ} (hA : ∀ a ∈ G.A, h a ≤ 0)
    (hB : ∀ b ∈ G.B, (d : ℤ) ≤ h b) (hd : 1 ≤ d)
    {dec : Decoder P} (hdec : dec.IsMinCost (G.linkCost ε)) {Φ : Finset ι}
    (hfail : P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) :
    ∃ a ∈ G.A, (∃ μ e, G.lab μ = some e ∧ a ∈ e) ∧ ∃ l : List V, (∀ x ∈ l, x ∈ steps) ∧
      SimpleCrossing G.B a l ∧ d ≤ l.length ∧ l.length ≤ Fintype.card ι ∧
      (∀ e ∈ stepEdges a l, ∃ μ, G.lab μ = some e) ∧ (stepEdges a l).Nodup ∧
      ((stepEdges a l).toFinset.filter fun e => ∃ v ∈ e, v ∈ G.A ∪ G.B).card ≤ 2 ∧
      ∃ C ⊆ (stepEdges a l).toFinset, (∀ e ∈ C, ∃ μ ∈ Φ, G.lab μ = some e) ∧
        2 * ∑ e ∈ C, Real.log (ε e) ≤
          ∑ e ∈ (stepEdges a l).toFinset, Real.log (ε e) := by
  set f : ι → F2 := F2.indicator Φ
  set r : ι → F2 := f + dec.decode (P.H *ᵥ f)
  have hHr : P.H *ᵥ r = 0 := by
    rw [show r = f + dec.decode (P.H *ᵥ f) from rfl, mulVec_add, hdec.1 f, F2.vec_add_self]
  obtain ⟨R, hR, hRcard, hsum⟩ := exists_oddLinks G.lab r
  have heven : ∀ v, v ∉ G.A → v ∉ G.B → ∑ e ∈ R, e.incidence {v} = 0 := by
    intro v hvA hvB
    by_cases hv : ∃ d, G.pos d = v
    · obtain ⟨d, rfl⟩ := hv
      rw [← hsum]
      have := congrFun hHr d
      simpa only [mulVec, dotProduct, G.H_eq, Pi.zero_apply] using this
    · refine sum_eq_zero fun e he => Sym2.incidence_eq_zero_of_forall_notMem ?_
      rintro u hu rfl
      obtain ⟨μ, -, hμ⟩ := hR e he
      exact hv (G.interior μ e hμ _ hu hvA hvB)
  have hodd : ∑ e ∈ R, e.incidence G.A ≠ 0 := by
    intro h0
    apply hfail
    funext o
    rw [← hsum] at h0
    simpa only [mulVec, dotProduct, G.L_eq, Pi.zero_apply] using h0
  obtain ⟨a, ha, b, hb, p, hp, hends⟩ := exists_isPath_of_relativeCycle heven hodd
  have hpR : ∀ e ∈ p.edges, e ∈ R := fun e he => by
    have := p.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at this
    exact mem_coe.1 this.1
  obtain ⟨l, hl, hlb, hsupport, hlstep⟩ := exists_stepEdges_with_support p
  have hlsteps : ∀ x ∈ l, x ∈ steps := by
    intro x hx
    obtain ⟨u, hu⟩ := hlstep x hx
    obtain ⟨μ, -, hμ⟩ := hR _ (hpR _ hu)
    simpa using hsteps μ _ _ hμ
  have hnodup : (stepEdges a l).Nodup := hl ▸ hp.isTrail.edges_nodup
  have hlen : d ≤ l.length := by
    have h1 := map_sum_le_length fun x hx => hh x (hlsteps x hx)
    have h2 := hA a ha
    have h3 := hB b hb
    rw [← hlb, map_add] at h3
    omega
  have hsubR : (stepEdges a l).toFinset ⊆ R := fun e he =>
    hpR e (hl ▸ List.mem_toFinset.1 he)
  have hne : (stepEdges a l) ≠ [] := by
    rw [ne_eq, ← List.length_eq_zero_iff, length_stepEdges]
    omega
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hne
  have cross : SimpleCrossing G.B a l := by
    rw [SimpleCrossing,hsupport,hlb]
    refine ⟨hp.support_nodup,hb,fun v hv h => ?_⟩
    rcases hends v hv (.inr h) with rfl | e
    · have := hA v ha
      have := hB v h
      omega
    · exact e
  refine ⟨a, ha, ?_, l, hlsteps, cross, hlen, ?_, fun e he => ?_, hnodup, ?_, ?_⟩
  · have hpos : 0 < l.length := by omega
    cases l with
    | nil => simp at hpos
    | cons x l =>
      obtain ⟨μ, -, hμ⟩ := hR _ (hsubR (List.mem_toFinset.2 (List.mem_cons_self)))
      exact ⟨μ, _, hμ, Sym2.mem_mk_left _ _⟩
  · rw [← length_stepEdges a l, ← List.toFinset_card_of_nodup hnodup]
    exact (card_le_card hsubR).trans hRcard
  · obtain ⟨μ, -, hμ⟩ := hR _ (hsubR (List.mem_toFinset.2 he))
    exact ⟨μ, hμ⟩
  · rw [hl]
    exact card_filter_edges_touch_le_two hp hends
  -- one fault of the residual error on every link of the path
  set E := (stepEdges a l).toFinset
  have hchoice : ∀ e ∈ E, ∃ μ, r μ ≠ 0 ∧ G.lab μ = some e := fun e he => hR e (hsubR he)
  have : Nonempty ι := ⟨(hchoice e₀ (List.mem_toFinset.2 he₀)).choose⟩
  choose! g hg using hchoice
  have hginj : Set.InjOn g E := fun e he e' he' heq => by
    have h1 := (hg e he).2
    rw [heq, (hg e' he').2] at h1
    exact (Option.some_injective _ h1).symm
  have hcost : ∀ e ∈ E, G.linkCost ε (g e) = -Real.log (ε e) := fun e he => by
    simp [linkCost, (hg e he).2]
  have hcost0 : ∀ μ, 0 ≤ G.linkCost ε μ := by
    intro μ
    unfold linkCost
    cases hμ : G.lab μ with
    | none => simp
    | some e => simpa using Real.log_nonpos (hε0 μ e hμ).le (hε1 μ e hμ)
  have hclosed : P.H *ᵥ F2.indicator (E.image g) = 0 := by
    funext d
    simp only [mulVec, dotProduct, F2.indicator_apply, mul_ite, mul_one, mul_zero, sum_ite_mem,
      univ_inter, Pi.zero_apply]
    rw [sum_image hginj, sum_congr rfl fun e he => by rw [G.H_eq, (hg e he).2]]
    simp only [Option.elim_some]
    rw [List.sum_toFinset _ hnodup, sum_incidence_stepEdges, hlb]
    refine Sym2.incidence_eq_zero_of_iff (iff_of_false ?_ ?_)
    · rintro rfl
      exact G.pos_notMem d (Or.inl ha)
    · rintro rfl
      exact G.pos_notMem d (Or.inr hb)
  have hhalf := hdec.cost_le_two_mul hcost0 f (s := E.image g)
    (fun μ hμ => by
      obtain ⟨e, he, rfl⟩ := mem_image.1 hμ
      exact (hg e he).1) hclosed
  rw [filter_image, sum_image hginj, sum_image (hginj.mono (coe_subset.2 (filter_subset _ _)))]
    at hhalf
  refine ⟨E.filter fun e => f (g e) ≠ 0, filter_subset _ _, fun e he => ?_, ?_⟩
  · obtain ⟨he, hf⟩ := mem_filter.1 he
    refine ⟨g e, ?_, (hg e he).2⟩
    by_contra hn
    exact hf (by simp [f, hn])
  · rw [sum_congr rfl hcost, sum_congr rfl fun e he => hcost e (mem_filter.1 he).1] at hhalf
    simp only [sum_neg_distrib] at hhalf
    linarith

open Classical in
/-- **A logical error of a minimum-cost decoder contains a path from `A` to `B` with half of its
cost on links that occurred.** -/
theorem exists_halfFaulty_path [DecidableEq ι] [DecidableEq V] {steps : Finset V}
    (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    (hε1 : ∀ μ e, G.lab μ = some e → ε e ≤ 1) (hε0 : ∀ μ e, G.lab μ = some e → 0 < ε e)
    {h : V →+ ℤ} (hh : ∀ x ∈ steps, h x ≤ 1) {d : ℕ} (hA : ∀ a ∈ G.A, h a ≤ 0)
    (hB : ∀ b ∈ G.B, (d : ℤ) ≤ h b) (hd : 1 ≤ d)
    {dec : Decoder P} (hdec : dec.IsMinCost (G.linkCost ε)) {Φ : Finset ι}
    (hfail : P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) :
    ∃ a ∈ G.A, (∃ μ e, G.lab μ = some e ∧ a ∈ e) ∧ ∃ l : List V, (∀ x ∈ l, x ∈ steps) ∧
      d ≤ l.length ∧ l.length ≤ Fintype.card ι ∧
      (∀ e ∈ stepEdges a l, ∃ μ, G.lab μ = some e) ∧ (stepEdges a l).Nodup ∧
      ((stepEdges a l).toFinset.filter fun e => ∃ v ∈ e, v ∈ G.A ∪ G.B).card ≤ 2 ∧
      ∃ C ⊆ (stepEdges a l).toFinset, (∀ e ∈ C, ∃ μ ∈ Φ, G.lab μ = some e) ∧
        2 * ∑ e ∈ C, Real.log (ε e) ≤
          ∑ e ∈ (stepEdges a l).toFinset, Real.log (ε e) := by
  obtain ⟨a,ha,hl,l,hs,-,hw⟩ :=
    G.exists_halfFaulty_simple_path hsteps hε1 hε0 hh hA hB hd hdec hfail
  exact ⟨a,ha,hl,l,hs,hw⟩

section Probability

variable [DecidableEq ι]

omit [AddCommGroup V] in
open Classical in
/-- **A given set `E` of links has half of its cost on links that occurred** with probability at
most `κ² ∏ 2 √(rate)`, if at most two of its links have a rate larger than the design rate, by a
factor of at most `κ`. -/
theorem prob_halfFaulty_le [DecidableEq V] {w : Finset ι → ℝ} {q : ι → ℝ}
    (hw : IsLocalStochastic w q) (lab : ι → Option (Sym2 V)) {ρ : Sym2 V → ℝ}
    {E : Finset (Sym2 V)} {T : Sym2 V → Prop} {κ : ℝ} (hκ : 1 ≤ κ) (hρ : ∀ e ∈ E, 0 < ρ e)
    (hrate : ∀ e ∈ E, linkRate lab q e ≤ (if T e then κ else 1) * ρ e)
    (hT : (E.filter T).card ≤ 2) :
    eventProb w (fun Φ => ∃ C ⊆ E, (∀ e ∈ C, ∃ μ ∈ Φ, lab μ = some e) ∧
        2 * ∑ e ∈ C, Real.log (ρ e) ≤ ∑ e ∈ E, Real.log (ρ e)) ≤
      κ ^ 2 * ∏ e ∈ E, 2 * √(ρ e) := by
  have hq : ∀ μ, 0 ≤ q μ := hw.rate_nonneg
  have hC : ∀ C ∈ E.powerset.filter fun C => 2 * ∑ e ∈ C, Real.log (ρ e) ≤ ∑ e ∈ E, Real.log (ρ e),
      eventProb w (fun Φ => ∀ e ∈ C, ∃ μ ∈ Φ, lab μ = some e) ≤ κ ^ 2 * ∏ e ∈ E, √(ρ e) := by
    intro C hC
    obtain ⟨hCE, hlog⟩ := mem_filter.1 hC
    rw [mem_powerset] at hCE
    have hpC : 0 < ∏ e ∈ C, ρ e := prod_pos fun e he => hρ e (hCE he)
    have hpE : 0 < ∏ e ∈ E, ρ e := prod_pos hρ
    have h1 : ∏ e ∈ C, ρ e ≤ ∏ e ∈ E, √(ρ e) := by
      rw [← Real.sqrt_prod _ fun e he => (hρ e he).le]
      refine Real.le_sqrt_of_sq_le ((Real.log_le_log_iff (by positivity) hpE).1 ?_)
      rw [Real.log_pow, Real.log_prod fun e he => (hρ e (hCE he)).ne',
        Real.log_prod fun e he => (hρ e he).ne']
      exact_mod_cast hlog
    have h2 : ∏ e ∈ C, (if T e then κ else 1) ≤ κ ^ 2 := by
      rw [prod_ite, prod_const, prod_const_one, mul_one]
      exact pow_le_pow_right₀ hκ ((card_le_card (filter_subset_filter _ hCE)).trans hT)
    calc eventProb w (fun Φ => ∀ e ∈ C, ∃ μ ∈ Φ, lab μ = some e)
        ≤ ∏ e ∈ C, linkRate lab q e := by
          rw [← sum_filter_eq_eventProb]
          exact hw.sum_forall_mem_label_le lab C
      _ ≤ ∏ e ∈ C, (if T e then κ else 1) * ρ e :=
          prod_le_prod₀ (fun e _ => linkRate_nonneg hq e) fun e he => hrate e (hCE he)
      _ = (∏ e ∈ C, if T e then κ else 1) * ∏ e ∈ C, ρ e := prod_mul_distrib
      _ ≤ κ ^ 2 * ∏ e ∈ E, √(ρ e) := mul_le_mul h2 h1 hpC.le (by positivity)
  have hprod : 0 ≤ κ ^ 2 * ∏ e ∈ E, √(ρ e) := by positivity
  refine (eventProb_le_sum hw.nonneg _
    (fun C Φ => ∀ e ∈ C, ∃ μ ∈ Φ, lab μ = some e) (fun Φ ⟨C, hCE, h1, h2⟩ =>
      ⟨C, mem_filter.2 ⟨mem_powerset.2 hCE, h2⟩, h1⟩) hC).trans ?_
  rw [sum_const, nsmul_eq_mul, prod_mul_distrib, prod_const]
  have hcard : ((E.powerset.filter fun C => 2 * ∑ e ∈ C, Real.log (ρ e) ≤
      ∑ e ∈ E, Real.log (ρ e)).card : ℝ) ≤ 2 ^ E.card := by
    exact_mod_cast (card_filter_le _ _).trans (card_powerset E).le
  calc _ ≤ 2 ^ E.card * (κ ^ 2 * ∏ e ∈ E, √(ρ e)) := mul_le_mul_of_nonneg_right hcard hprod
    _ = _ := by ring

open Classical in
/-- The factor `κ` for the links that touch the boundary and `1` for all others. -/
noncomputable def boundaryFactor (κ : ℝ) (e : Sym2 V) : ℝ :=
  if ∃ v ∈ e, v ∈ G.A ∪ G.B then κ else 1

open Classical in
/-- The event of `exists_halfFaulty_path` for one walk: the walk that starts at `a` and has the
steps `l` consists of links, repeats no link, has at most two links at the boundary, and at least
half of its cost lies on links that occurred. -/
def HalfFaultyWalk [DecidableEq V] (ε : Sym2 V → ℝ) (a : V) (l : List V) (Φ : Finset ι) : Prop :=
  ((∀ e ∈ stepEdges a l, ∃ μ, G.lab μ = some e) ∧ (stepEdges a l).Nodup ∧
    ((stepEdges a l).toFinset.filter fun e => ∃ v ∈ e, v ∈ G.A ∪ G.B).card ≤ 2) ∧
  ∃ C ⊆ (stepEdges a l).toFinset, (∀ e ∈ C, ∃ μ ∈ Φ, G.lab μ = some e) ∧
    2 * ∑ e ∈ C, Real.log (ε e) ≤
      ∑ e ∈ (stepEdges a l).toFinset, Real.log (ε e)

open Classical in
/-- The probability of `HalfFaultyWalk` is at most `κ² ∏ 2 √(ε e)` over the edges `e` of the
walk. -/
theorem prob_halfFaultyWalk_le [DecidableEq V] (hε0 : ∀ μ e, G.lab μ = some e → 0 < ε e)
    {w : Finset ι → ℝ} {q : ι → ℝ} (hw : IsLocalStochastic w q) {κ : ℝ} (hκ : 1 ≤ κ)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor κ e * ε e) (a : V) (l : List V) :
    eventProb w (G.HalfFaultyWalk ε a l) ≤
      κ ^ 2 * ((stepEdges a l).map fun e => 2 * √(ε e)).prod := by
  by_cases hg : (∀ e ∈ stepEdges a l, ∃ μ, G.lab μ = some e) ∧ (stepEdges a l).Nodup ∧
      ((stepEdges a l).toFinset.filter fun e => ∃ v ∈ e, v ∈ G.A ∪ G.B).card ≤ 2
  · have h1 := prob_halfFaulty_le hw G.lab hκ (E := (stepEdges a l).toFinset) (ρ := ε)
      (fun e he => by
        obtain ⟨μ, hμ⟩ := hg.1 e (List.mem_toFinset.1 he)
        exact hε0 μ e hμ)
      (fun e _ => hrate e) hg.2.2
    refine (eventProb_mono hw.nonneg fun Φ h => h.2).trans (h1.trans_eq ?_)
    rw [List.prod_toFinset _ hg.2.1]
  · rw [eventProb_eq_zero fun Φ h => hg h.1]
    have : 0 ≤ ((stepEdges a l).map fun e => 2 * √(ε e)).prod := List.prod_nonneg fun y hy => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      positivity
    positivity

/-- The reversal of a step. -/
def negStep {steps : Finset V} (hneg : ∀ x ∈ steps, -x ∈ steps) (x : steps) : steps :=
  ⟨-x.val, hneg x.val x.property⟩

/-- `exists_halfFaulty_path` in terms of the finite sets of non-backtracking words. -/
theorem exists_halfFaultyWalk [DecidableEq V] {steps : Finset V} (hneg : ∀ x ∈ steps, -x ∈ steps)
    (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    (hε1 : ∀ μ e, G.lab μ = some e → ε e ≤ 1) (hε0 : ∀ μ e, G.lab μ = some e → 0 < ε e)
    {h : V →+ ℤ} (hh : ∀ x ∈ steps, h x ≤ 1) {d : ℕ} (hA : ∀ a ∈ G.A, h a ≤ 0)
    (hB : ∀ b ∈ G.B, (d : ℤ) ≤ h b) (hd : 1 ≤ d)
    {S : Finset V} (hS : ∀ a ∈ G.A, ∀ μ e, G.lab μ = some e → a ∈ e → a ∈ S)
    {dec : Decoder P} (hdec : dec.IsMinCost (G.linkCost ε)) {Φ : Finset ι}
    (hΦ : P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0) :
    ∃ a ∈ S, ∃ n ∈ Icc d (Fintype.card ι), ∃ l ∈ NBWord.words (negStep hneg) n,
      G.HalfFaultyWalk ε a (l.map Subtype.val) Φ := by
  obtain ⟨a, ha, ⟨μ, e, hμ, hae⟩, l, hl, hdl, hlN, hlk, hnd, hT, hC⟩ :=
    G.exists_halfFaulty_path hsteps hε1 hε0 hh hA hB hd hdec hΦ
  lift l to List steps using hl
  rw [List.length_map] at hdl hlN
  refine ⟨a, hS a ha μ e hμ hae, l.length, mem_Icc.2 ⟨hdl, hlN⟩, l,
    NBWord.mem_words.2 ⟨rfl, ?_⟩, ⟨hlk, hnd, hT⟩, hC⟩
  have h1 := isChain_ne_neg_of_nodup hnd
  rw [List.isChain_map] at h1
  exact h1.imp fun x y hxy h => hxy (congrArg Subtype.val h)

/-- The walks of length `n + 1` from `a` together have probability at most `κ² K ρ ^ n`. -/
theorem prob_exists_word_le [DecidableEq V] {steps : Finset V} (hneg : ∀ x ∈ steps, -x ∈ steps)
    (hε0 : ∀ μ e, G.lab μ = some e → 0 < ε e) {w : Finset ι → ℝ} {q : ι → ℝ}
    (hw : IsLocalStochastic w q) {κ : ℝ} (hκ : 1 ≤ κ)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor κ e * ε e) {ρ K : ℝ} (hρ0 : 0 < ρ)
    (hsum : ∀ u, ∑ x ∈ steps, 2 * √(ε s(u, u + x)) / (ρ + 2 * √(ε s(u, u + x))) ≤ 1)
    (hK0 : 0 ≤ K) (hK : ∀ u, ∀ x ∈ steps, ρ + 2 * √(ε s(u, u + x)) ≤ K) (a : V) (n : ℕ) :
    eventProb w (fun Φ => ∃ l ∈ NBWord.words (negStep hneg) (n + 1),
      G.HalfFaultyWalk ε a (l.map Subtype.val) Φ) ≤ κ ^ 2 * (K * ρ ^ n) := by
  let act : V → steps → V := fun u x => u + x.val
  let W : V → steps → ℝ := fun u x => 2 * √(ε s(u, u + x.val))
  have hW : ∀ (l : List steps) (a : V),
      ((stepEdges a (l.map Subtype.val)).map fun e => 2 * √(ε e)).prod =
        NBWord.weight act W a l := by
    intro l
    induction l with
    | nil => intro; rfl
    | cons x l ih => intro a; simp only [List.map_cons, stepEdges_cons, List.prod_cons, ih]; rfl
  have h1 : ∀ l ∈ NBWord.words (negStep hneg) (n + 1),
      eventProb w (G.HalfFaultyWalk ε a (l.map Subtype.val)) ≤
        κ ^ 2 * NBWord.weight act W a l := fun l _ =>
    hW l a ▸ G.prob_halfFaultyWalk_le hε0 hw hκ hrate a (l.map Subtype.val)
  have h2 : ∑ l ∈ NBWord.words (negStep hneg) (n + 1), NBWord.weight act W a l ≤ K * ρ ^ n := by
    refine NBWord.sum_words_le (fun u x => ?_) (fun u x => ?_) hρ0 (fun u => ?_) hK0
      (fun u (x : steps) => hK u x.val x.property) n a
    · positivity
    · simp only [act, negStep, add_neg_cancel_right, Sym2.eq_swap]
    · exact (sum_coe_sort steps fun x => 2 * √(ε s(u, u + x)) /
        (ρ + 2 * √(ε s(u, u + x)))).trans_le (hsum u)
  refine (eventProb_le_sum hw.nonneg _ _ (fun Φ h => h) h1).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

open Classical in
/-- **Threshold bound for weighted matching.** Let the noise be local stochastic, let the rate of
every link `e` be at most `ε e` (at most `κ ε e` if the link touches the boundary), and let the
decoder minimize the cost `-log (ε e)`. If `∑ e, 2 √(ε e) / (ρ + 2 √(ε e)) ≤ 1` for the edges `e` at
every vertex, with `ρ < 1`, and if every path from `A` to `B` has at least `d` links, then a logical
error has probability at most `|S| κ² K ρ ^ (d - 1) / (1 - ρ)`, where `S` contains the vertices of
`A` at which a link ends. -/
theorem prob_logicalFail_le [DecidableEq V] {steps : Finset V} (hneg : ∀ x ∈ steps, -x ∈ steps)
    (hsteps : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ steps)
    (hε1 : ∀ μ e, G.lab μ = some e → ε e ≤ 1) (hε0 : ∀ μ e, G.lab μ = some e → 0 < ε e)
    {h : V →+ ℤ} (hh : ∀ x ∈ steps, h x ≤ 1) {d : ℕ} (hA : ∀ a ∈ G.A, h a ≤ 0)
    (hB : ∀ b ∈ G.B, (d : ℤ) ≤ h b) (hd : 1 ≤ d)
    {S : Finset V} (hS : ∀ a ∈ G.A, ∀ μ e, G.lab μ = some e → a ∈ e → a ∈ S)
    {dec : Decoder P} (hdec : dec.IsMinCost (G.linkCost ε))
    {w : Finset ι → ℝ} {q : ι → ℝ} (hw : IsLocalStochastic w q) {κ : ℝ} (hκ : 1 ≤ κ)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor κ e * ε e)
    {ρ K : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsum : ∀ u, ∑ x ∈ steps, 2 * √(ε s(u, u + x)) / (ρ + 2 * √(ε s(u, u + x))) ≤ 1)
    (hK0 : 0 ≤ K) (hK : ∀ u, ∀ x ∈ steps, ρ + 2 * √(ε s(u, u + x)) ≤ K) :
    ∑ Φ with P.L *ᵥ (F2.indicator Φ + dec.decode (P.H *ᵥ F2.indicator Φ)) ≠ 0, w Φ ≤
      S.card * (κ ^ 2 * (K * (ρ ^ (d - 1) / (1 - ρ)))) := by
  rw [sum_filter_eq_eventProb, ← nsmul_eq_mul, ← sum_const]
  refine eventProb_le_sum hw.nonneg S _
    (fun Φ hΦ => G.exists_halfFaultyWalk hneg hsteps hε1 hε0 hh hA hB hd hS hdec hΦ) fun a _ => ?_
  have hstep : ∀ n ∈ Icc d (Fintype.card ι),
      eventProb w (fun Φ => ∃ l ∈ NBWord.words (negStep hneg) n,
        G.HalfFaultyWalk ε a (l.map Subtype.val) Φ) ≤ κ ^ 2 * (K * ρ ^ (n - 1)) := by
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := (mem_Icc.1 hn).1; omega⟩
    exact G.prob_exists_word_le hneg hε0 hw hκ hrate hρ0 hsum hK0 hK a n
  refine (eventProb_le_sum hw.nonneg _ _ (fun Φ h => h) hstep).trans ?_
  rw [← mul_sum, ← mul_sum]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK0) (by positivity)
  calc ∑ n ∈ Icc d (Fintype.card ι), ρ ^ (n - 1)
      = ∑ n ∈ Ico (d - 1) (Fintype.card ι), ρ ^ n := by
        refine sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ fun _ _ => rfl <;>
          (intro n hn; simp only [mem_Icc, mem_Ico] at *; omega)
    _ ≤ ρ ^ (d - 1) / (1 - ρ) := geom_sum_Ico_le_of_lt_one hρ0.le hρ1

end Probability

end MatchingGraph
